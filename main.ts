// A Rubik's cube solver for make.fun's rubiks-cube-solver-01: short solutions in the half-turn metric.
//
// Every solution is split into three parts: an opening, a middle that stays inside the subgroup
// H = <U, D, R2, L2, F2, B2>, and an ending. Opening and ending use all 18 moves; the middle is found by a search
// inside H. Each cube is looked at along its three axes, as itself and as its inverse (six views). The phase-one
// coordinates of a cube do not change when it is multiplied on the left by an element of H, so endings are never
// enumerated as moves: a list of all phase-one states up to six moves from solved, relabelled per view, gives the
// start of every opening. Work is counted, never timed, so two runs write the same answers.
// Plain JavaScript, so Node 22 runs it as it is.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = Number(process.argv[2] ?? 1e8); // counted search steps for the whole set

// ---------- the facelets: Kociemba's order, faces U R F D L B, rows as seen from outside ----------
const NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const POS = [], FACE = [];
for (let f = 0; f < 6; f++)
  for (let r = 0; r < 3; r++)
    for (let c = 0; c < 3; c++) {
      const a = c - 1, b = 1 - r;
      POS.push([[a, 1, -b], [1, b, -a], [a, b, 1], [a, -1, b], [-1, b, a], [-a, b, -1]][f]);
      FACE.push(f);
    }
const same = (p, q) => p[0] === q[0] && p[1] === q[1] && p[2] === q[2];
const dot = (p, q) => p[0] * q[0] + p[1] * q[1] + p[2] * q[2];
const faceOf = (n) => NORMAL.findIndex((m) => same(m, n));
const faceletAt = (p, f) => POS.findIndex((q, i) => FACE[i] === f && same(p, q));
// A quarter turn of a vector, clockwise as seen from the tip of the axis n.
const quarter = (n, v) => {
  const d = dot(n, v);
  return [n[0] * d - n[1] * v[2] + n[2] * v[1], n[1] * d - n[2] * v[0] + n[0] * v[2], n[2] * d - n[0] * v[1] + n[1] * v[0]];
};
// Moves the stickers by rot: only those of one layer (a face turn), or all of them with their colours renamed
// (the whole cube turned in the hand).
function rotate(s, rot, layer) {
  const out = s.slice();
  for (let i = 0; i < 54; i++)
    if (!layer || layer(POS[i])) out[faceletAt(rot(POS[i]), faceOf(rot(NORMAL[FACE[i]])))] = layer ? s[i] : faceOf(rot(NORMAL[s[i]]));
  return out;
}

// ---------- cubies ----------
const CORNER = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EDGE = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const stickers = (p) => [...POS.keys()].filter((i) => same(POS[i], p));
const det = (a, b, c) => a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
// A corner's facelets: the U or D one first, then the other two, turning the same way round at every corner.
const CF = CORNER.map((p) => {
  const [a, b, c] = stickers(p).sort((i, j) => (FACE[i] % 3 ? 1 : 0) - (FACE[j] % 3 ? 1 : 0));
  return det(NORMAL[FACE[a]], NORMAL[FACE[b]], NORMAL[FACE[c]]) < 0 ? [a, b, c] : [a, c, b];
});
// An edge's facelets: the U or D one first, else the F or B one, so every move of H keeps the orientation.
const EF = EDGE.map((p) => stickers(p).sort((i, j) => [0, 2, 1][FACE[i] % 3] - [0, 2, 1][FACE[j] % 3]));
const CC = CF.map((fs) => fs.map((i) => FACE[i]));
const EC = EF.map((fs) => fs.map((i) => FACE[i]));

// A cube as cubies: cp[i] is the corner at place i, co[i] where its U or D sticker sits; ep, eo the same for edges.
function parse(s) {
  const c = { cp: [], co: [], ep: [], eo: [] };
  CF.forEach((fs, i) => {
    const col = fs.map((k) => s[k]);
    c.co[i] = col.findIndex((x) => x % 3 === 0);
    c.cp[i] = CC.findIndex((cc) => cc.every((x) => col.includes(x)));
  });
  EF.forEach((fs, i) => {
    const col = fs.map((k) => s[k]);
    c.ep[i] = EC.findIndex((ec) => ec.includes(col[0]) && ec.includes(col[1]));
    c.eo[i] = col[0] === EC[c.ep[i]][0] ? 0 : 1;
  });
  return c;
}
// a then b.
const mul = (a, b) => ({
  cp: b.cp.map((p) => a.cp[p]),
  co: b.cp.map((p, i) => (a.co[p] + b.co[i]) % 3),
  ep: b.ep.map((p) => a.ep[p]),
  eo: b.ep.map((p, i) => (a.eo[p] + b.eo[i]) % 2),
});
function inverse(c) {
  const d = { cp: [], co: [], ep: [], eo: [] };
  c.cp.forEach((p, i) => { d.cp[p] = i; d.co[p] = (3 - c.co[i]) % 3; });
  c.ep.forEach((p, i) => { d.ep[p] = i; d.eo[p] = c.eo[i]; });
  return d;
}
const ID = parse(FACE);
// Move m = 3 x face + power (0 clockwise quarter, 1 half, 2 counter-clockwise quarter).
const MOVE = [];
for (let f = 0; f < 6; f++) {
  const q = parse(rotate(FACE, (v) => quarter(NORMAL[f], v), (p) => dot(p, NORMAL[f]) === 1));
  for (let k = 0, m = q; k < 3; k++, m = mul(m, q)) MOVE[3 * f + k] = m;
}
const run = (c, moves) => moves.reduce((x, m) => mul(x, MOVE[m]), c);
const solved = (c) => ['cp', 'co', 'ep', 'eo'].every((k) => c[k].every((x, i) => x === ID[k][i]));
const inv = (m) => m - (m % 3) + 2 - (m % 3);
const HM = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const ISH = MOVE.map((_, m) => HM.includes(m));
const MF = Uint8Array.from(MOVE, (_, m) => (m / 3) | 0);
// Moves allowed after a turn of face l (index l + 1, 0 at the start): never the same face, and of two opposite
// faces (which commute) only U before D, R before L, F before B.
const ALLOW = [-1, 0, 1, 2, 3, 4, 5].map((l) => MOVE.reduce((a, _, m) => (MF[m] === l || MF[m] === l - 3 ? a : a | (1 << m)), 0));
const permute = (p, q) => q.map((i) => p[i]); // p then q, on places only

// ---------- coordinates and their move tables ----------
const choose = (n, k) => { let r = n < k ? 0 : 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return r; };
const twist = (c) => c.co.slice(0, 7).reduce((t, x) => 3 * t + x, 0);
const flip = (c) => c.eo.slice(0, 11).reduce((t, x) => 2 * t + x, 0);
const slice = (c) => { let s = 0, k = 0; c.ep.forEach((e, p) => { if (e >= 8) s += choose(p, ++k); }); return s; };
const SLICE0 = 494; // the slice coordinate of every cube in H
function withTwist(t) {
  const co = [];
  let sum = 0;
  for (let i = 6; i >= 0; i--, t = Math.floor(t / 3)) sum += co[i] = t % 3;
  co[7] = (3 - (sum % 3)) % 3;
  return { ...ID, co };
}
function withFlip(f) {
  const eo = [];
  let sum = 0;
  for (let i = 10; i >= 0; i--, f >>= 1) sum += eo[i] = f & 1;
  eo[11] = sum & 1;
  return { ...ID, eo };
}
function withSlice(s) {
  const ep = [];
  for (let p = 11, k = 4, a = 8, b = 0; p >= 0; p--)
    if (k && s >= choose(p, k)) { s -= choose(p, k--); ep[p] = a++; } else ep[p] = b++;
  return { ...ID, ep };
}
function rank(p, n) {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    r = r * (n - i) + c;
  }
  return r;
}
function unrank(r, n) {
  const code = [];
  for (let i = n - 1; i >= 0; i--) { code[i] = r % (n - i); r = Math.floor(r / (n - i)); }
  const pool = [...Array(n).keys()];
  return code.map((c) => pool.splice(c, 1)[0]);
}
const TM = new Uint16Array(2187 * 18), FM = new Uint16Array(2048 * 18), SM = new Uint16Array(495 * 18);
const CPM = new Uint16Array(40320 * 18), UDM = new Uint16Array(40320 * 10), SPM = new Uint8Array(24 * 10);
for (let m = 0; m < 18; m++) {
  for (let t = 0; t < 2187; t++) TM[t * 18 + m] = twist(mul(withTwist(t), MOVE[m]));
  for (let f = 0; f < 2048; f++) FM[f * 18 + m] = flip(mul(withFlip(f), MOVE[m]));
  for (let s = 0; s < 495; s++) SM[s * 18 + m] = slice(mul(withSlice(s), MOVE[m]));
}
const tmp = new Int8Array(8);
for (let r = 0; r < 40320; r++) {
  const p = unrank(r, 8);
  for (let m = 0; m < 18; m++) {
    for (let i = 0; i < 8; i++) tmp[i] = p[MOVE[m].cp[i]];
    CPM[r * 18 + m] = rank(tmp, 8);
  }
  for (let k = 0; k < 10; k++) {
    for (let i = 0; i < 8; i++) tmp[i] = p[MOVE[HM[k]].ep[i]];
    UDM[r * 10 + k] = rank(tmp, 8);
  }
}
for (let r = 0; r < 24; r++) {
  const p = unrank(r, 4);
  HM.forEach((m, k) => { SPM[r * 10 + k] = rank(MOVE[m].ep.slice(8).map((q) => p[q - 8]), 4); });
}

// ---------- distance tables ----------
// Distances over pairs (a, b) of coordinates, a moved by table A (row length sa, columns ka), b by B (sb, kb).
function bfs(na, nb, start, A, sa, ka, B, sb, kb) {
  const n = na * nb, T = new Uint8Array(n).fill(255);
  T[start] = 0;
  for (let d = 0, grew = true; grew; d++) {
    grew = false;
    for (let i = 0; i < n; i++) {
      if (T[i] !== d) continue;
      const a = ((i / nb) | 0) * sa, b = (i % nb) * sb;
      for (let k = 0; k < ka.length; k++) {
        const j = A[a + ka[k]] * nb + (nb > 1 ? B[b + kb[k]] : 0);
        if (T[j] === 255) { T[j] = d + 1; grew = true; }
      }
    }
  }
  return T;
}
const ALL = Uint8Array.from(MOVE.keys()), TEN = Uint8Array.from(HM.keys()), HMA = Uint8Array.from(HM);
const TS = bfs(2187, 495, SLICE0, TM, 18, ALL, SM, 18, ALL);
const FS = bfs(2048, 495, SLICE0, FM, 18, ALL, SM, 18, ALL);
const CS = bfs(40320, 24, 0, CPM, 18, HMA, SPM, 10, TEN);
const ES = bfs(40320, 24, 0, UDM, 10, TEN, SPM, 10, TEN);
const CD = bfs(40320, 1, 0, CPM, 18, HMA, null, 0, TEN); // corners alone, inside H

// Every phase-one state up to six moves from solved, in a hash table (key + 1, then distance | moves that lower it << 3),
// and as lists by distance: these are the endings, and the exact distance near the end of an opening.
const key = (t, f, s) => (t * 2048 + f) * 495 + s; // up to 2.2e9: unsigned 32 bits
const HB = 21, HMASK = (2 << HB) - 2, HT = new Uint32Array(2 << HB); // pairs side by side: one cache line a probe
function slot(k) {
  let i = (Math.imul(k ^ (k >>> 13), 0x5bd1e995) >>> (32 - HB)) << 1;
  while (HT[i] !== 0 && HT[i] !== k + 1) i = (i + 2) & HMASK;
  return i;
}
const LT = [], LF = [], LS = [];
{
  const AT = new Uint16Array(1 << 21), AF = new Uint16Array(1 << 21), AS = new Uint16Array(1 << 21);
  AS[0] = SLICE0;
  HT[slot(key(0, 0, SLICE0))] = key(0, 0, SLICE0) + 1;
  for (let d = 0, lo = 0, hi = 1; ; d++) { // the states d moves out sit at lo .. hi - 1
    LT.push(AT.subarray(lo, hi)); LF.push(AF.subarray(lo, hi)); LS.push(AS.subarray(lo, hi));
    if (d === 6) break;
    let n = hi;
    for (let i = lo; i < hi; i++)
      for (let m = 0; m < 18; m++) {
        const t = TM[AT[i] * 18 + m], f = FM[AF[i] * 18 + m], s = SM[AS[i] * 18 + m], k = key(t, f, s), j = slot(k);
        const back = 1 << (3 + inv(m));
        if (HT[j] === 0) { HT[j] = k + 1; HT[j + 1] = (d + 1) | back; AT[n] = t; AF[n] = f; AS[n++] = s; }
        else if ((HT[j + 1] & 7) === d + 1) HT[j + 1] |= back;
      }
    lo = hi;
    hi = n;
  }
}
// Every state within seven moves, as three bits inside one 32-bit word of a 16 MB filter (false hits only cost time).
const BW = new Int32Array(1 << 22);
let bword = 0;
function bbits(k) {
  let h = Math.imul(k ^ (k >>> 16), 0x7feb352d);
  h = Math.imul(h ^ (h >>> 15), 0x846ca68b);
  h ^= h >>> 16;
  bword = h >>> 10;
  return (1 << (h & 31)) | (1 << ((h >>> 5) & 31)) | (1 << (Math.imul(h, 0x9e3779b1) >>> 27));
}
for (let d = 0; d <= 6; d++)
  for (let i = 0; i < LT[d].length; i++)
    for (let m = 0; m < 18; m++) {
      const b = bbits(key(TM[LT[d][i] * 18 + m], FM[LF[d][i] * 18 + m], SM[LS[d][i] * 18 + m]));
      BW[bword] |= b;
    }

// ---------- views: the cube turned so that one of its axes is U-D, as it is or inverted ----------
const TW = [...Array(2187).keys()].map((t) => withTwist(t).co);
const FL = [...Array(2048).keys()].map((f) => withFlip(f).eo);
const SL = [...Array(495).keys()].map((k) => withSlice(k).ep);
const AXES = [(v) => v, (v) => [-v[1], v[0], v[2]], (v) => [v[0], v[2], -v[1]]];
function views(s) {
  return AXES.flatMap((rot) => {
    const back = [0, 1, 2, 3, 4, 5].map((g) => NORMAL.findIndex((n) => faceOf(rot(n)) === g));
    const c = parse(rotate(s, rot));
    return [false, true].map((isInv) => {
      const x = isInv ? inverse(c) : c;
      // The phase-one coordinates of (ending then x), each a relabelling of the ending's own.
      const T = new Uint16Array(2187), F = new Uint16Array(2048), S = new Uint16Array(495);
      for (let t = 0; t < 2187; t++) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + ((TW[t][x.cp[i]] + x.co[i]) % 3); T[t] = v; }
      for (let f = 0; f < 2048; f++) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + (FL[f][x.ep[i]] ^ x.eo[i]); F[f] = v; }
      for (let k = 0; k < 495; k++) { let v = 0, c = 0; for (let p = 0; p < 12; p++) if (SL[k][x.ep[p]] >= 8) v += choose(p, ++c); S[k] = v; }
      return { x, isInv, back, T, F, S };
    });
  });
}
// A view's move list as moves of the cube as given.
function original(V, seq) {
  const s = V.isInv ? seq.slice().reverse().map(inv) : seq;
  return s.map((m) => 3 * V.back[(m / 3) | 0] + (m % 3));
}
// Merges neighbouring turns of one face (also across a turn of the opposite face).
function simplify(seq) {
  const out = [];
  for (const m of seq) {
    const g = (m / 3) | 0;
    let j = out.length - 1;
    if (j >= 0 && ((out[j] / 3) | 0) % 3 === g % 3 && ((out[j] / 3) | 0) !== g) j--;
    if (j >= 0 && ((out[j] / 3) | 0) === g) {
      const q = ((out[j] % 3) + (m % 3) + 2) % 4;
      if (q === 0) out.splice(j, 1);
      else out[j] = 3 * g + q - 1;
    } else out.push(m);
  }
  return out;
}

// ---------- the search ----------
let steps = 0, limit = Infinity, stopped = false;
let cube, V, E0, E1, E2, eLen, seqs, endFace = -1;
const path = new Uint8Array(32), mid = new Uint8Array(32);

// The actual move lists of the current ending state (all of its shortest ones), found by walking down the distances.
function endings() {
  const out = [], seq = [];
  // seq holds the ending's moves last first; cp, ep are those moves then the view's cube (one move more on the left
  // at each step down).
  const walk = (t, f, s, d, next, cp, ep) => {
    if (d === 0) {
      out.push({ m: seq.slice().reverse(), cp: rank(cp, 8), ep });
      return;
    }
    const mask = HT[slot(key(t, f, s)) + 1] >>> 3;
    for (let k = 0; k < 18; k++)
      if ((mask >> k) & 1) {
        const em = inv(k), g = (em / 3) | 0, M = MOVE[em];
        if (g === next || (next >= 0 && next === g - 3)) continue;
        seq.push(em);
        walk(TM[t * 18 + k], FM[f * 18 + k], SM[s * 18 + k], d - 1, g, cp.map((p) => M.cp[p]), ep.map((p) => M.ep[p]));
        seq.pop();
      }
  };
  walk(E0, E1, E2, eLen, -1, V.x.cp, V.x.ep);
  return out;
}

function middle(cp, ud, sp, r, last, n) {
  steps++;
  if (r === 0) return cp === 0 && ud === 0 && sp === 0;
  if (CS[cp * 24 + sp] > r || ES[ud * 24 + sp] > r) return false;
  for (let k = 0; k < 10; k++) {
    const m = HM[k], g = (m / 3) | 0;
    if (g === last || g === last - 3 || (r === 1 && g === endFace)) continue;
    mid[n] = m;
    if (middle(CPM[cp * 18 + m], UDM[ud * 10 + k], SPM[sp * 10 + k], r - 1, g, n + 1)) return true;
  }
  return false;
}

// An opening of n moves brought (ending then view cube) into H: try every ending move list with a middle.
function found(n) {
  if (seqs === null) seqs = endings();
  const L = n + eLen, last = n ? (path[n - 1] / 3) | 0 : -1;
  for (const q of seqs) {
    const b = cube.best - L - 1;
    if (b < 0) return;
    let cp = q.cp;
    for (let i = 0; i < n; i++) cp = CPM[cp * 18 + path[i]];
    if (CD[cp] > b) continue;
    let ep = q.ep;
    for (let i = 0; i < n; i++) ep = permute(ep, MOVE[path[i]].ep);
    const ud = rank(ep, 8), sp = rank(ep.slice(8).map((e) => e - 8), 4);
    endFace = q.m.length ? (q.m[0] / 3) | 0 : -1;
    for (let d = Math.max(CS[cp * 24 + sp], ES[ud * 24 + sp]); d <= b; d++)
      if (middle(cp, ud, sp, d, last, 0)) {
        const moves = simplify(original(V, [...path.subarray(0, n), ...mid.subarray(0, d), ...q.m]));
        if (moves.length < cube.best && solved(run(cube.c, moves))) { cube.best = moves.length; cube.sol = moves; }
        break;
      }
  }
}

// The opening from a state that passed the two phase-one tables for r moves left.
function open(t, f, s, r, last, n) {
  if (++steps > limit) { stopped = true; return; }
  if (r === 0) {
    if (t === 0 && f === 0 && s === SLICE0 && (n === 0 || !ISH[path[n - 1]])) found(n);
    return;
  }
  let mask = ALLOW[last + 1];
  if (r <= 7) {
    const k = key(t, f, s);
    if (r === 7) {
      const b = bbits(k);
      if ((BW[bword] & b) !== b) return;
    } else {
      const j = slot(k);
      if (HT[j] === 0) return;
      const v = HT[j + 1], d = v & 7;
      if (d > r) return;
      if (d === r) return exact(v, t, f, s, r, last, n); // no slack left
    }
  }
  const t18 = t * 18, f18 = f * 18, s18 = s * 18, r1 = r - 1;
  while (mask) {
    const m = 31 - Math.clz32(mask & -mask);
    mask &= mask - 1;
    const t2 = TM[t18 + m], s2 = SM[s18 + m];
    if (TS[t2 * 495 + s2] > r1) continue;
    const f2 = FM[f18 + m];
    if (FS[f2 * 495 + s2] > r1) continue;
    path[n] = m;
    open(t2, f2, s2, r1, MF[m], n + 1);
    if (stopped) return;
  }
}

// The rest of an opening from a state exactly r moves from H (v its table value): only moves that bring H closer.
function exact(v, t, f, s, r, last, n) {
  let mask = ALLOW[last + 1] & (v >>> 3);
  const t18 = t * 18, f18 = f * 18, s18 = s * 18;
  while (mask) {
    const m = 31 - Math.clz32(mask & -mask);
    mask &= mask - 1;
    path[n] = m;
    if (r === 1) { steps++; found(n + 1); continue; }
    if (++steps > limit) { stopped = true; return; }
    const t2 = TM[t18 + m], f2 = FM[f18 + m], s2 = SM[s18 + m];
    exact(HT[slot(key(t2, f2, s2)) + 1], t2, f2, s2, r - 1, MF[m], n + 1);
    if (stopped) return;
  }
}

// Every solution of outer length L (opening + ending) with an ending of e moves, over the six views.
function unit(c, L, e) {
  cube = c;
  eLen = e;
  for (let v = 0; v < 6; v++) {
    if (2 * e === L && v % 2) continue; // an inverse view only swaps opening and ending
    V = c.V[v];
    const lt = LT[e], lf = LF[e], ls = LS[e];
    for (let i = 0; i < lt.length; i++) {
      if (c.best <= L) return;
      E0 = lt[i]; E1 = lf[i]; E2 = ls[i]; seqs = null;
      steps++;
      const t = V.T[E0], f = V.F[E1], s = V.S[E2];
      if (TS[t * 495 + s] <= L - e && FS[f * 495 + s] <= L - e) open(t, f, s, L - e, -1, 0);
      if (stopped) return;
    }
  }
}

// ---------- the set ----------
const ids = readdirSync(IN).filter((id) => /^i\d+$/.test(id)).sort();
const cubes = ids.map((id) => {
  const s = [...readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim()].map((ch) => 'URFDLB'.indexOf(ch));
  return { id, c: parse(s), V: views(s), best: 99, sol: [], next: 0 };
});
// Outer lengths up to 11 are cheap: run them for every cube (and 12 with no ending if one is still unsolved).
for (const c of cubes) {
  for (let L = 0; L <= 11; L++) for (let e = 0; e <= Math.min(6, L >> 1); e++) unit(c, L, e);
  for (let L = 12; c.best === 99 && L <= 20; L++) unit(c, L, 0);
}
// Then units of outer length 12 and 13 (and 14), each to the cube where it is worth most for its typical cost.
const PLAN = [[12, 5], [12, 4], [12, 3], [12, 2], [12, 1], [12, 6], [12, 0], [13, 6], [13, 5], [13, 3], [13, 4], [13, 2], [13, 1], [13, 0], [14, 6], [14, 5], [14, 4], [14, 3], [14, 2], [14, 1], [14, 0]];
const COST = { 12: [8, 2.3, 2.1, 1.8, 1.6, 1.3, 3.3], 13: [86, 26, 24, 22, 19, 18, 13], 14: [900, 270, 250, 230, 200, 190, 130] };
const value = (b) => (b >= 19 ? 100 : b === 18 ? 50 : b === 17 ? 20 : b === 16 ? 4 : b === 15 ? 0.5 : 0);
limit = BUDGET;
while (!stopped) {
  let pick = null, top = 0;
  for (const c of cubes) {
    while (c.next < PLAN.length && PLAN[c.next][0] >= c.best) c.next++;
    if (c.next === PLAN.length) continue;
    const [L, e] = PLAN[c.next], p = value(c.best) / COST[L][e] ** 0.4;
    if (p > top) { top = p; pick = c; }
  }
  if (!pick) break;
  const [L, e] = PLAN[pick.next++];
  unit(pick, L, e);
}

const NAME = (m) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3];
for (const c of cubes) {
  mkdirSync(join(OUT, c.id), { recursive: true });
  writeFileSync(join(OUT, c.id, 'solution.txt'), c.sol.map(NAME).join(' ') + '\n');
}
process.stderr.write(`steps ${steps} lengths ${cubes.map((c) => c.best).join(' ')}\n`);
