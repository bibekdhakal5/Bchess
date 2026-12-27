// BCHESS engine - High-speed Browser / Web Worker UCI pawn-only search engine.
'use strict';

(function (globalScope) {
    const WHITE = 0;
    const BLACK = 1;
    const MF_CAP = 1;
    const MF_DOUBLE = 2;

    const TT_EXACT = 0;
    const TT_LOWER = 1;
    const TT_UPPER = 2;

    const MATE = 30000;
    const MAX_PLY = 96;
    const MAX_MOVES = 128;
    const MAX_MULTIPV = 3;
    const HISTORY_CAPACITY = 1024;

    const FILE_A = 0x01010101 | 0;
    const FILE_H = 0x80808080 | 0;
    const NOT_FILE_A = ~FILE_A;
    const NOT_FILE_H = ~FILE_H;

    // 32-bit halves: lo = ranks 1..4 (sq 0..31), hi = ranks 5..8 (sq 32..63)
    const RANK_1_LO = 0x000000FF | 0;
    const RANK_2_LO = 0x0000FF00 | 0;
    const RANK_3_LO = 0x00FF0000 | 0;
    const RANK_6_HI = 0x0000FF00 | 0;
    const RANK_7_HI = 0x00FF0000 | 0;
    const RANK_8_HI = 0xFF000000 | 0;

    const eval_params = {
        pawn_value: 300,
        advanced_squared: 8,
        rank5: 30,
        rank6: 200,
        passed: [0, 20, 45, 95, 190, 380, 650, 0],
        connected_passed: 90,
        undefended_attacked: 180,
        defended_attacker_tempo: 80,
        safe_mobility: 7,
        home_guard: 35,
        unmoved_flexibility: 8,
        self_blocked: 20,
        edge_file_penalty: 5,
    };

    const MOVE_NONE = 0;
    const move_from = (m) => m & 63;
    const move_to = (m) => (m >> 6) & 63;
    const move_flags = (m) => (m >> 12) & 15;
    const encode_move = (f, t, fl = 0) => (f | (t << 6) | (fl << 12)) & 0xFFFF;
    const advance = (side, sq) => (side === WHITE ? (sq >> 3) : 7 - (sq >> 3));
    const is_sideways = (m) => (move_from(m) >> 3) === (move_to(m) >> 3);
    const clamp = (v, lo, hi) => (v < lo ? lo : v > hi ? hi : v);

    function popcount32(x) {
        x = x - ((x >>> 1) & 0x55555555);
        x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
        return Math.imul((x + (x >>> 4)) & 0x0F0F0F0F, 0x01010101) >>> 24;
    }

    // Zobrist keys (two 32-bit ints per 64-bit key)
    const zob_piece_lo = [new Int32Array(64), new Int32Array(64)];
    const zob_piece_hi = [new Int32Array(64), new Int32Array(64)];
    const zob_moved_lo = new Int32Array(64);
    const zob_moved_hi = new Int32Array(64);
    let zob_side_lo = 0;
    let zob_side_hi = 0;

    // Bitboard lookup tables (32-bit lo/hi halves)
    const cone_lo = [new Int32Array(64), new Int32Array(64)];
    const cone_hi = [new Int32Array(64), new Int32Array(64)];
    const orig_lo = [new Int32Array(64), new Int32Array(64)];
    const orig_hi = [new Int32Array(64), new Int32Array(64)];
    const fwd_atk_lo = [new Int32Array(64), new Int32Array(64)];
    const fwd_atk_hi = [new Int32Array(64), new Int32Array(64)];
    const lmr_table = Array.from({ length: MAX_PLY }, () => new Int32Array(MAX_MOVES));

    function init_tables() {
        // Deterministic 32-bit PRNG (xorshift32)
        let seed = 0x9E3779B9 | 0;
        const nxt32 = () => {
            seed ^= seed << 13;
            seed ^= seed >>> 17;
            seed ^= seed << 5;
            return seed | 0;
        };
        for (let c = 0; c < 2; ++c) {
            for (let i = 0; i < 64; ++i) {
                zob_piece_lo[c][i] = nxt32();
                zob_piece_hi[c][i] = nxt32();
            }
        }
        for (let i = 0; i < 64; ++i) {
            zob_moved_lo[i] = nxt32();
            zob_moved_hi[i] = nxt32();
        }
        zob_side_lo = nxt32();
        zob_side_hi = nxt32();

        for (let side = WHITE; side <= BLACK; ++side) {
            const dir = side === WHITE ? 1 : -1;
            for (let sq = 0; sq < 64; ++sq) {
                const rank = sq >> 3;
                const file = sq & 7;
                let clo = 0, chi = 0;
                for (let r = rank + dir; r >= 0 && r < 8; r += dir) {
                    for (let df = -1; df <= 1; ++df) {
                        const f = file + df;
                        if (f >= 0 && f < 8) {
                            const bit = r * 8 + f;
                            if (bit < 32) clo |= 1 << bit;
                            else chi |= 1 << (bit - 32);
                        }
                    }
                }
                cone_lo[side][sq] = clo;
                cone_hi[side][sq] = chi;

                let olo = 0, ohi = 0;
                const attack_rank = rank - dir;
                if (attack_rank >= 0 && attack_rank < 8) {
                    for (let df = -1; df <= 1; df += 2) {
                        const f = file + df;
                        if (f >= 0 && f < 8) {
                            const bit = attack_rank * 8 + f;
                            if (bit < 32) olo |= 1 << bit;
                            else ohi |= 1 << (bit - 32);
                        }
                    }
                }
                orig_lo[side][sq] = olo;
                orig_hi[side][sq] = ohi;

                let alo = 0, ahi = 0;
                const ar = rank + dir;
                if (ar >= 0 && ar < 8) {
                    if (file > 0) {
                        const bit = ar * 8 + file - 1;
                        if (bit < 32) alo |= 1 << bit;
                        else ahi |= 1 << (bit - 32);
                    }
                    if (file < 7) {
                        const bit = ar * 8 + file + 1;
                        if (bit < 32) alo |= 1 << bit;
                        else ahi |= 1 << (bit - 32);
                    }
                }
                fwd_atk_lo[side][sq] = alo;
                fwd_atk_hi[side][sq] = ahi;
            }
        }

        for (let d = 0; d < MAX_PLY; ++d) {
            for (let m = 0; m < MAX_MOVES; ++m) {
                lmr_table[d][m] = (d >= 3 && m >= 2)
                    ? Math.trunc(0.75 + (Math.log(d) * Math.log(m)) / 2.25)
                    : 0;
            }
        }
    }

    function makeUndo() {
        return {
            key_lo: 0, key_hi: 0,
            unmoved_lo: 0, unmoved_hi: 0,
            captured: -1, moved_from: 0, moved_to: 0, winner: -1,
            hist_size: 0, history_head: 0, history_slot: 0,
            ov_lo: 0, ov_hi: 0,
        };
    }

    class Position {
        constructor() {
            this.board = new Int8Array(64);
            this.moved = new Uint8Array(64);
            this.pawns_lo = new Int32Array(2);
            this.pawns_hi = new Int32Array(2);
            this.unmoved_lo = 0;
            this.unmoved_hi = 0;
            this.pawn_count = new Uint8Array(2);
            this.side = WHITE;
            this.winner = -1;
            this.key_lo = 0;
            this.key_hi = 0;
            this.hist_lo = new Int32Array(HISTORY_CAPACITY);
            this.hist_hi = new Int32Array(HISTORY_CAPACITY);
            this.hist_size = 0;
            this.history_head = 0;
        }

        clone() {
            const c = new Position();
            c.board.set(this.board);
            c.moved.set(this.moved);
            c.pawns_lo.set(this.pawns_lo);
            c.pawns_hi.set(this.pawns_hi);
            c.unmoved_lo = this.unmoved_lo;
            c.unmoved_hi = this.unmoved_hi;
            c.pawn_count.set(this.pawn_count);
            c.side = this.side;
            c.winner = this.winner;
            c.key_lo = this.key_lo;
            c.key_hi = this.key_hi;
            c.hist_lo.set(this.hist_lo);
            c.hist_hi.set(this.hist_hi);
            c.hist_size = this.hist_size;
            c.history_head = this.history_head;
            return c;
        }

        set_start() {
            this.board.fill(-1);
            this.moved.fill(0);
            for (let c = 0; c < 8; ++c) {
                this.board[c] = WHITE;
                this.board[56 + c] = BLACK;
            }
            this.pawns_lo[WHITE] = RANK_1_LO;
            this.pawns_hi[WHITE] = 0;
            this.pawns_lo[BLACK] = 0;
            this.pawns_hi[BLACK] = RANK_8_HI;
            this.pawn_count[WHITE] = 8;
            this.pawn_count[BLACK] = 8;
            this.unmoved_lo = RANK_1_LO;
            this.unmoved_hi = RANK_8_HI;
            this.side = WHITE;
            this.winner = -1;
            let klo = 0, khi = 0;
            for (let i = 0; i < 64; ++i) {
                const p = this.board[i];
                if (p >= 0) {
                    klo ^= zob_piece_lo[p][i];
                    khi ^= zob_piece_hi[p][i];
                }
            }
            this.key_lo = klo;
            this.key_hi = khi;
            this.hist_lo.fill(0);
            this.hist_hi.fill(0);
            this.hist_lo[0] = klo;
            this.hist_hi[0] = khi;
            this.hist_size = 1;
            this.history_head = 0;
        }

        is_unmoved(sq) {
            return sq < 32
                ? (this.unmoved_lo & (1 << sq)) !== 0
                : (this.unmoved_hi & (1 << (sq - 32))) !== 0;
        }

        terminal_win() {
            return this.winner >= 0;
        }

        make_generated_move(m, u) {
            const f = move_from(m);
            const t = move_to(m);
            const p = this.board[f];
            const cap = this.board[t];

            u.key_lo = this.key_lo;
            u.key_hi = this.key_hi;
            u.unmoved_lo = this.unmoved_lo;
            u.unmoved_hi = this.unmoved_hi;
            u.captured = cap;
            u.moved_from = this.moved[f];
            u.moved_to = this.moved[t];
            u.winner = this.winner;
            u.hist_size = this.hist_size;
            u.history_head = this.history_head;

            let klo = this.key_lo;
            let khi = this.key_hi;

            if (cap >= 0) {
                klo ^= zob_piece_lo[cap][t];
                khi ^= zob_piece_hi[cap][t];
            }
            if (u.moved_from) {
                klo ^= zob_moved_lo[f];
                khi ^= zob_moved_hi[f];
            }
            if (u.moved_to) {
                klo ^= zob_moved_lo[t];
                khi ^= zob_moved_hi[t];
            }

            klo ^= zob_piece_lo[p][f] ^ zob_piece_lo[p][t] ^ zob_moved_lo[t] ^ zob_side_lo;
            khi ^= zob_piece_hi[p][f] ^ zob_piece_hi[p][t] ^ zob_moved_hi[t] ^ zob_side_hi;

            this.board[f] = -1;
            this.moved[f] = 0;
            this.board[t] = p;
            this.moved[t] = 1;

            if (f < 32) {
                const fb = 1 << f;
                this.unmoved_lo &= ~fb;
                this.pawns_lo[p] &= ~fb;
            } else {
                const fb = 1 << (f - 32);
                this.unmoved_hi &= ~fb;
                this.pawns_hi[p] &= ~fb;
            }

            if (t < 32) {
                const tb = 1 << t;
                this.pawns_lo[p] |= tb;
                if (cap >= 0) {
                    this.pawns_lo[cap] &= ~tb;
                    this.pawn_count[cap]--;
                }
            } else {
                const tb = 1 << (t - 32);
                this.pawns_hi[p] |= tb;
                if (cap >= 0) {
                    this.pawns_hi[cap] &= ~tb;
                    this.pawn_count[cap]--;
                }
            }

            this.side ^= 1;
            this.key_lo = klo;
            this.key_hi = khi;

            if ((p === WHITE && t >= 56) || (p === BLACK && t < 8) || this.pawn_count[this.side] === 0) {
                this.winner = p;
            }

            const irreversible = ((f >> 3) !== (t >> 3)) || cap >= 0;
            const next = (this.history_head + 1) & (HISTORY_CAPACITY - 1);
            u.history_slot = next;
            u.ov_lo = this.hist_lo[next];
            u.ov_hi = this.hist_hi[next];
            this.history_head = next;
            this.hist_lo[next] = klo;
            this.hist_hi[next] = khi;
            this.hist_size = irreversible ? 1 : (this.hist_size < HISTORY_CAPACITY ? this.hist_size + 1 : HISTORY_CAPACITY);
        }

        make_move(m, u) {
            const f = move_from(m);
            const t = move_to(m);
            const fl = move_flags(m);
            if (this.board[f] !== this.side) return false;
            if (fl & MF_DOUBLE) {
                if (!this.is_unmoved(f) || this.board[t] !== -1) return false;
                if (this.board[(f + t) >> 1] !== -1) return false;
            } else if (fl & MF_CAP) {
                if (this.board[t] < 0 || this.board[t] === this.side) return false;
            } else if (this.board[t] !== -1) {
                return false;
            }
            this.make_generated_move(m, u);
            return true;
        }

        undo_move(m, u) {
            const f = move_from(m);
            const t = move_to(m);
            const p = this.board[t];
            const cap = u.captured;

            if (t < 32) {
                const tb = 1 << t;
                this.pawns_lo[p] &= ~tb;
                if (cap >= 0) {
                    this.pawns_lo[cap] |= tb;
                    this.pawn_count[cap]++;
                }
            } else {
                const tb = 1 << (t - 32);
                this.pawns_hi[p] &= ~tb;
                if (cap >= 0) {
                    this.pawns_hi[cap] |= tb;
                    this.pawn_count[cap]++;
                }
            }

            if (f < 32) this.pawns_lo[p] |= 1 << f;
            else this.pawns_hi[p] |= 1 << (f - 32);

            this.board[f] = p;
            this.moved[f] = u.moved_from;
            this.board[t] = cap;
            this.moved[t] = u.moved_to;
            this.unmoved_lo = u.unmoved_lo;
            this.unmoved_hi = u.unmoved_hi;
            this.key_lo = u.key_lo;
            this.key_hi = u.key_hi;
            this.side ^= 1;
            this.winner = u.winner;
            this.hist_lo[u.history_slot] = u.ov_lo;
            this.hist_hi[u.history_slot] = u.ov_hi;
            this.history_head = u.history_head;
            this.hist_size = u.hist_size;
        }

        repetition_count() {
            let cnt = 0;
            const klo = this.key_lo;
            const khi = this.key_hi;
            const mask = HISTORY_CAPACITY - 1;
            for (let d = 2; d < this.hist_size; d += 2) {
                const i = (this.history_head - d) & mask;
                if (this.hist_lo[i] === klo && this.hist_hi[i] === khi) {
                    if (++cnt >= 2) return cnt;
                }
            }
            return 0;
        }
    }

    function generate_moves(p, out) {
        let n = 0;
        const us = p.side;
        const dir = us === WHITE ? 1 : -1;
        const board = p.board;

        for (let half = 0; half < 2; ++half) {
            let b = half === 0 ? p.pawns_lo[us] : p.pawns_hi[us];
            const offset = half === 0 ? 0 : 32;
            const unm = half === 0 ? p.unmoved_lo : p.unmoved_hi;
            while (b !== 0) {
                const lsb = b & -b;
                const bit = 31 - Math.clz32(lsb);
                b ^= lsb;
                const s = offset + bit;
                const r = s >> 3;
                const c = s & 7;
                const fr = r + dir;

                if (fr >= 0 && fr < 8) {
                    const to = (fr << 3) + c;
                    if (board[to] < 0) {
                        out[n++] = encode_move(s, to);
                        if ((unm & lsb) !== 0) {
                            const to2 = ((fr + dir) << 3) + c;
                            if (to2 >= 0 && to2 < 64 && board[to2] < 0) {
                                out[n++] = encode_move(s, to2, MF_DOUBLE);
                            }
                        }
                    }
                    if (c > 0) {
                        const target = (fr << 3) + c - 1;
                        if (board[target] >= 0 && board[target] !== us) {
                            out[n++] = encode_move(s, target, MF_CAP);
                        }
                    }
                    if (c < 7) {
                        const target = (fr << 3) + c + 1;
                        if (board[target] >= 0 && board[target] !== us) {
                            out[n++] = encode_move(s, target, MF_CAP);
                        }
                    }
                }
                if (c > 0 && board[s - 1] < 0) out[n++] = encode_move(s, s - 1);
                if (c < 7 && board[s + 1] < 0) out[n++] = encode_move(s, s + 1);
            }
        }
        return n;
    }

    function generate_captures(p, out) {
        let n = 0;
        const us = p.side;
        const dir = us === WHITE ? 1 : -1;
        const board = p.board;

        for (let half = 0; half < 2; ++half) {
            let b = half === 0 ? p.pawns_lo[us] : p.pawns_hi[us];
            const offset = half === 0 ? 0 : 32;
            while (b !== 0) {
                const lsb = b & -b;
                const s = offset + (31 - Math.clz32(lsb));
                b ^= lsb;
                const r = s >> 3;
                const c = s & 7;
                const fr = r + dir;
                if (fr >= 0 && fr < 8) {
                    if (c > 0) {
                        const t = (fr << 3) + c - 1;
                        if (board[t] >= 0 && board[t] !== us) out[n++] = encode_move(s, t, MF_CAP);
                    }
                    if (c < 7) {
                        const t = (fr << 3) + c + 1;
                        if (board[t] >= 0 && board[t] !== us) out[n++] = encode_move(s, t, MF_CAP);
                    }
                }
            }
        }
        return n;
    }

    function has_goal_move(p) {
        const side = p.side;
        const board = p.board;
        if (side === WHITE) {
            let b = p.pawns_hi[WHITE] & RANK_7_HI;
            while (b !== 0) {
                const lsb = b & -b;
                const from = 32 + (31 - Math.clz32(lsb));
                b ^= lsb;
                const f = from & 7;
                if (board[from + 8] < 0) return true;
                if (f > 0 && board[from + 7] === BLACK) return true;
                if (f < 7 && board[from + 9] === BLACK) return true;
            }
        } else {
            let b = p.pawns_lo[BLACK] & RANK_2_LO;
            while (b !== 0) {
                const lsb = b & -b;
                const from = 31 - Math.clz32(lsb);
                b ^= lsb;
                const f = from & 7;
                if (board[from - 8] < 0) return true;
                if (f > 0 && board[from - 9] === WHITE) return true;
                if (f < 7 && board[from - 7] === WHITE) return true;
            }
        }
        return false;
    }

    // Must be called BEFORE make_move (p.side is the moving side)
    function is_passed_push(p, m) {
        const s = move_from(m);
        const t = move_to(m);
        const side = p.side;
        const dir = side === WHITE ? 1 : -1;
        const dr = (t >> 3) - (s >> 3);
        if (dr !== dir && dr !== 2 * dir) return false;
        const opp = side ^ 1;
        return ((p.pawns_lo[opp] & cone_lo[side][t]) | (p.pawns_hi[opp] & cone_hi[side][t])) === 0;
    }

    // Must be called BEFORE make_move (p.side is the moving side)
    function see_sign(p, m) {
        const t = move_to(m);
        const s = move_from(m);
        const side = p.side;
        const opp = side ^ 1;
        let us_lo = p.pawns_lo[side] & orig_lo[side][t];
        let us_hi = p.pawns_hi[side] & orig_hi[side][t];
        if (s < 32) us_lo &= ~(1 << s);
        else us_hi &= ~(1 << (s - 32));
        const th_lo = p.pawns_lo[opp] & orig_lo[opp][t];
        const th_hi = p.pawns_hi[opp] & orig_hi[opp][t];
        const u = popcount32(us_lo) + popcount32(us_hi);
        const d = popcount32(th_lo) + popcount32(th_hi);
        if (move_flags(m) & MF_CAP) return d <= u ? 1 : 0;
        return d > u ? -1 : 0;
    }

    // 4-way set-associative Transposition Table
    let tt_key_lo = new Int32Array(0);
    let tt_key_hi = new Int32Array(0);
    let tt_moves = new Uint16Array(0);
    let tt_scores = new Int16Array(0);
    let tt_depths = new Int8Array(0);
    let tt_flags = new Uint8Array(0);
    let tt_ages = new Uint8Array(0);
    let tt_mask = 0;
    let tt_size = 0;
    let tt_generation = 0;

    function resize_tt(mb) {
        mb = clamp(mb, 1, 256);
        const bytes = mb * 1024 * 1024;
        const buckets = Math.max(1024, Math.floor(bytes / 64));
        let size = 1;
        while (size * 2 <= buckets) size *= 2;
        tt_size = size;
        tt_mask = size - 1;
        const total = size * 4;
        tt_key_lo = new Int32Array(total);
        tt_key_hi = new Int32Array(total);
        tt_moves = new Uint16Array(total);
        tt_scores = new Int16Array(total);
        tt_depths = new Int8Array(total);
        tt_flags = new Uint8Array(total);
        tt_ages = new Uint8Array(total);
    }

    function tt_clear() {
        if (tt_size === 0) resize_tt(16);
        tt_key_lo.fill(0);
        tt_key_hi.fill(0);
        tt_moves.fill(0);
        tt_scores.fill(0);
        tt_depths.fill(0);
        tt_flags.fill(0);
        tt_ages.fill(0);
        tt_generation = (tt_generation + 1) & 63;
    }

    const tt_to = (s, ply) => (s > MATE - 1000 ? s + ply : s < -MATE + 1000 ? s - ply : s);
    const tt_from = (s, ply) => (s > MATE - 1000 ? s - ply : s < -MATE + 1000 ? s + ply : s);

    // Pre-allocated search buffers (zero GC during search)
    const move_buf = Array.from({ length: MAX_PLY + 2 }, () => new Uint16Array(MAX_MOVES));
    const score_buf = Array.from({ length: MAX_PLY + 2 }, () => new Int32Array(MAX_MOVES));
    const qcap_buf = Array.from({ length: MAX_PLY + 2 }, () => new Uint16Array(MAX_MOVES));
    const qquiet_buf = Array.from({ length: MAX_PLY + 2 }, () => new Uint16Array(MAX_MOVES));
    const qord_buf = Array.from({ length: MAX_PLY + 2 }, () => new Int32Array(MAX_MOVES));
    const tried_buf = Array.from({ length: MAX_PLY + 2 }, () => new Uint16Array(MAX_MOVES));
    const undo_buf = Array.from({ length: MAX_PLY + 4 }, makeUndo);
    const scratch_moves = new Uint16Array(MAX_MOVES);
    const scratch_undo = makeUndo();

    const killers = Array.from({ length: MAX_PLY }, () => new Uint16Array(2));
    const history_table = new Int32Array(2 * 64 * 64);
    const countermove = new Uint16Array(2 * 64 * 64);
    const prev_from_ply = new Int32Array(MAX_PLY + 2);
    const prev_to_ply = new Int32Array(MAX_PLY + 2);

    let stop_flag = false;
    let nodes = 0;
    let max_nodes = 0;
    let start_time = 0;
    let last_time_check = 0;
    let time_limit_ms = 0;
    let use_time = false;

    let current_depth = 0;
    let selective_depth = 0;
    let current_score = 0;
    let current_root_move = MOVE_NONE;
    let previous_root_move = MOVE_NONE;

    let active_multipv = 1;
    let configured_multipv = 1;
    let configured_opening = 12;
    let root_position = new Position();
    let position_plies = 0;

    const isWorker = typeof WorkerGlobalScope !== 'undefined' && globalScope instanceof WorkerGlobalScope;
    let outputCallback = null;

    function emit_line(line) {
        if (isWorker) {
            globalScope.postMessage(line);
        } else if (typeof outputCallback === 'function') {
            outputCallback(line);
        } else {
            console.log(line);
        }
    }

    const clamp_history = (v) => clamp(v, -32000, 32000);
    const hist_idx = (side, f, t) => ((side << 12) | (f << 6) | t);

    function repetition_score(root_score) {
        if (root_score >= -40) return -35;
        if (root_score <= -150) return 0;
        return -Math.trunc((35 * (root_score + 150)) / 110);
    }

    function check_time() {
        if (stop_flag) return true;
        if (max_nodes && nodes >= max_nodes) {
            stop_flag = true;
            return true;
        }
        if ((nodes & 2047) !== 0) return false;
        const now = performance.now();
        if (use_time && now - last_time_check >= 8) {
            last_time_check = now;
            if (now - start_time >= time_limit_ms) {
                stop_flag = true;
                return true;
            }
        }
        return false;
    }

    function score_move(p, m, tt_move, ply) {
        const f = move_from(m);
        const t = move_to(m);
        const side = p.side;
        if (
            (side === WHITE && t >= 56) ||
            (side === BLACK && t < 8) ||
            ((move_flags(m) & MF_CAP) && p.pawn_count[side ^ 1] === 1)
        ) {
            return 2000000;
        }
        if (m === tt_move) return 1000000;
        if (move_flags(m) & MF_CAP) {
            return 100000 + see_sign(p, m) * 10000 + advance(side, t) * 1000;
        }
        if (m === killers[ply][0]) return 90000;
        if (m === killers[ply][1]) return 89000;
        if (ply > 0 && m === countermove[hist_idx(side ^ 1, prev_from_ply[ply - 1], prev_to_ply[ply - 1])]) {
            return 88000;
        }
        return history_table[hist_idx(side, f, t)];
    }

    function evaluate(p) {
        let score = 0;
        const side_to_move = p.side;
        const all_lo = p.pawns_lo[WHITE] | p.pawns_lo[BLACK];
        const all_hi = p.pawns_hi[WHITE] | p.pawns_hi[BLACK];

        for (let side = WHITE; side <= BLACK; ++side) {
            const sign = side === WHITE ? 1 : -1;
            const opp = side ^ 1;
            const own_lo = p.pawns_lo[side];
            const own_hi = p.pawns_hi[side];
            const en_lo = p.pawns_lo[opp];
            const en_hi = p.pawns_hi[opp];

            let passed_lo = 0;
            let passed_hi = 0;

            for (let half = 0; half < 2; ++half) {
                let b = half === 0 ? own_lo : own_hi;
                const offset = half === 0 ? 0 : 32;
                const unm = half === 0 ? p.unmoved_lo : p.unmoved_hi;
                while (b !== 0) {
                    const lsb = b & -b;
                    const sq = offset + (31 - Math.clz32(lsb));
                    b ^= lsb;

                    const a = advance(side, sq);
                    const file = sq & 7;
                    score += sign * a * a * eval_params.advanced_squared;
                    if (a === 5) score += sign * eval_params.rank5;
                    if (a === 6) score += sign * eval_params.rank6;
                    if (file === 0 || file === 7) score -= sign * eval_params.edge_file_penalty;
                    if ((unm & lsb) !== 0) score += sign * eval_params.unmoved_flexibility;

                    if (((en_lo & cone_lo[side][sq]) | (en_hi & cone_hi[side][sq])) === 0 && a < 7) {
                        if (half === 0) passed_lo |= lsb;
                        else passed_hi |= lsb;
                        score += sign * eval_params.passed[a];
                    }
                }
            }

            // Forward push targets & self-blocked pawns
            let pushed_lo, pushed_hi;
            if (side === WHITE) {
                pushed_hi = (own_hi << 8) | (own_lo >>> 24);
                pushed_lo = own_lo << 8;
            } else {
                pushed_lo = (own_lo >>> 8) | (own_hi << 24);
                pushed_hi = own_hi >>> 8;
            }
            const push_lo = pushed_lo & ~all_lo;
            const push_hi = pushed_hi & ~all_hi;
            const blk_lo = pushed_lo & all_lo;
            const blk_hi = pushed_hi & all_hi;
            score -= sign * (popcount32(blk_lo) + popcount32(blk_hi)) * eval_params.self_blocked;

            // Enemy pawn attacks
            let ea_lo = 0, ea_hi = 0;
            for (let half = 0; half < 2; ++half) {
                let ep = half === 0 ? en_lo : en_hi;
                const offset = half === 0 ? 0 : 32;
                while (ep !== 0) {
                    const lsb = ep & -ep;
                    const es = offset + (31 - Math.clz32(lsb));
                    ep ^= lsb;
                    ea_lo |= fwd_atk_lo[opp][es];
                    ea_hi |= fwd_atk_hi[opp][es];
                }
            }

            const safe_lo = push_lo & ~ea_lo;
            const safe_hi = push_hi & ~ea_hi;
            score += sign * (popcount32(safe_lo) + popcount32(safe_hi)) * eval_params.safe_mobility;

            // Attacked & undefended pawns (bigger penalty when opponent is to move)
            const atk_pen = side_to_move !== side
                ? eval_params.undefended_attacked
                : eval_params.defended_attacker_tempo;
            for (let half = 0; half < 2; ++half) {
                let atk = half === 0 ? (own_lo & ea_lo) : (own_hi & ea_hi);
                const offset = half === 0 ? 0 : 32;
                while (atk !== 0) {
                    const lsb = atk & -atk;
                    const sq = offset + (31 - Math.clz32(lsb));
                    atk ^= lsb;
                    if (((orig_lo[side][sq] & own_lo) | (orig_hi[side][sq] & own_hi)) === 0) {
                        score -= sign * atk_pen;
                    }
                }
            }

            // Home guard when enemy threatens back ranks
            if (side === WHITE) {
                const opp_adv = en_lo & (RANK_2_LO | RANK_3_LO);
                if (opp_adv !== 0 && popcount32(own_lo & (RANK_1_LO | RANK_2_LO)) >= 2) {
                    score += eval_params.home_guard;
                }
            } else {
                const opp_adv = en_hi & (RANK_7_HI | RANK_6_HI);
                if (opp_adv !== 0 && popcount32(own_hi & (RANK_7_HI | RANK_8_HI)) >= 2) {
                    score -= eval_params.home_guard;
                }
            }

            // Connected passed pawns
            const adj_lo = ((passed_lo & NOT_FILE_A) >>> 1) | ((passed_lo & NOT_FILE_H) << 1);
            const adj_hi = ((passed_hi & NOT_FILE_A) >>> 1) | ((passed_hi & NOT_FILE_H) << 1);
            score += sign * (popcount32(passed_lo & adj_lo) + popcount32(passed_hi & adj_hi)) * eval_params.connected_passed;
        }

        score += (p.pawn_count[WHITE] - p.pawn_count[BLACK]) * eval_params.pawn_value;

        // Unstoppable passed-pawn race
        let min_w = MAX_PLY;
        let min_b = MAX_PLY;
        let has_w = false;
        let has_b = false;

        for (let side = WHITE; side <= BLACK; ++side) {
            const opp = side ^ 1;
            const dir = side === WHITE ? 1 : -1;
            const en_lo = p.pawns_lo[opp];
            const en_hi = p.pawns_hi[opp];

            for (let half = 0; half < 2; ++half) {
                let b = half === 0 ? p.pawns_lo[side] : p.pawns_hi[side];
                const offset = half === 0 ? 0 : 32;
                const unm = half === 0 ? p.unmoved_lo : p.unmoved_hi;
                while (b !== 0) {
                    const lsb = b & -b;
                    const sq = offset + (31 - Math.clz32(lsb));
                    b ^= lsb;

                    const r = advance(side, sq);
                    if (r >= 7) continue;
                    if (((en_lo & cone_lo[side][sq]) | (en_hi & cone_hi[side][sq])) !== 0) continue;

                    let clear = true;
                    const file = sq & 7;
                    for (let rank = (sq >> 3) + dir; side === WHITE ? rank < 7 : rank > 0; rank += dir) {
                        if (p.board[(rank << 3) + file] >= 0) {
                            clear = false;
                            break;
                        }
                    }
                    if (!clear) continue;

                    let steps = 7 - r;
                    const second = (sq >> 3) + 2 * dir;
                    if ((unm & lsb) !== 0 && second >= 0 && second < 8) {
                        const first_sq = (((sq >> 3) + dir) << 3) + file;
                        const second_sq = (second << 3) + file;
                        if (p.board[first_sq] < 0 && p.board[second_sq] < 0) steps--;
                    }
                    if (side_to_move === side) steps = steps > 0 ? steps - 1 : 0;

                    if (side === WHITE) {
                        if (steps < min_w) min_w = steps;
                        has_w = true;
                    } else {
                        if (steps < min_b) min_b = steps;
                        has_b = true;
                    }
                }
            }
        }

        if (has_w && has_b) {
            if (min_w < min_b) score += 1600 - 40 * min_w;
            else if (min_b < min_w) score -= 1600 - 40 * min_b;
        } else if (has_w) {
            score += 1600 - 40 * min_w;
        } else if (has_b) {
            score -= 1600 - 40 * min_b;
        }

        return p.side === WHITE ? score : -score;
    }

    function qsearch(p, alpha, beta, ply) {
        if (ply > selective_depth) selective_depth = ply;
        if (ply >= MAX_PLY - 1) return evaluate(p);
        if (check_time()) return 0;
        nodes++;
        if (p.terminal_win()) return -MATE + ply;
        if (p.repetition_count() >= 2) return repetition_score(current_score);

        const stand = evaluate(p);
        if (stand >= beta) return beta;
        if (stand > alpha) alpha = stand;

        const caps = qcap_buf[ply];
        const quiet = qquiet_buf[ply];
        const ord = qord_buf[ply];
        const nc = generate_captures(p, caps);
        let nq = 0;

        // Include promotions / 6th-rank pushes in quiescence
        const side = p.side;
        const dir = side === WHITE ? 1 : -1;
        for (let half = 0; half < 2; ++half) {
            let b = half === 0 ? p.pawns_lo[side] : p.pawns_hi[side];
            const offset = half === 0 ? 0 : 32;
            while (b !== 0) {
                const lsb = b & -b;
                const s = offset + (31 - Math.clz32(lsb));
                b ^= lsb;
                const fr = (s >> 3) + dir;
                if (fr >= 0 && fr < 8) {
                    const t = (fr << 3) + (s & 7);
                    const adv = advance(side, t);
                    if ((adv === 6 || adv === 7) && p.board[t] < 0) {
                        quiet[nq++] = encode_move(s, t);
                    }
                }
            }
        }

        for (let i = 0; i < nc; ++i) {
            ord[i] = see_sign(p, caps[i]) * 1000 + advance(side, move_to(caps[i])) * 100;
        }

        const u = undo_buf[ply];
        for (let i = 0; i < nc; ++i) {
            let bi = i;
            for (let j = i + 1; j < nc; ++j) {
                if (ord[j] > ord[bi]) bi = j;
            }
            const tm = caps[i]; caps[i] = caps[bi]; caps[bi] = tm;
            const ts = ord[i]; ord[i] = ord[bi]; ord[bi] = ts;

            const m = caps[i];
            p.make_generated_move(m, u);
            if (p.terminal_win()) {
                p.undo_move(m, u);
                return MATE - ply;
            }
            const s = -qsearch(p, -beta, -alpha, ply + 1);
            p.undo_move(m, u);
            if (stop_flag) return 0;
            if (s >= beta) return beta;
            if (s > alpha) alpha = s;
        }

        for (let i = 0; i < nq; ++i) {
            const m = quiet[i];
            p.make_generated_move(m, u);
            if (p.terminal_win()) {
                p.undo_move(m, u);
                return MATE - ply;
            }
            const s = -qsearch(p, -beta, -alpha, ply + 1);
            p.undo_move(m, u);
            if (stop_flag) return 0;
            if (s >= beta) return beta;
            if (s > alpha) alpha = s;
        }

        return alpha;
    }

    const LMP = [0, 4, 7, 12, 19];

    function search(p, depth, alpha, beta, ply, allow_null = true) {
        if (ply > selective_depth) selective_depth = ply;
        if (ply >= MAX_PLY - 1) return evaluate(p);
        if (ply > 0) {
            if (p.terminal_win()) return -MATE + ply;
            if (p.repetition_count() >= 2) return repetition_score(current_score);
        }

        const pv = (beta - alpha) > 1;
        if (depth <= 0) return qsearch(p, alpha, beta, ply);
        if (check_time()) return 0;
        nodes++;

        // Immediate winning move check
        if (has_goal_move(p)) return MATE - ply;

        let tt_move = MOVE_NONE;
        let tt_hit = false;
        let tte_score = 0;
        let tte_depth = 0;
        let tte_flag = 0;

        if (tt_size > 0) {
            const base = ((p.key_lo & tt_mask) >>> 0) * 4;
            for (let i = 0; i < 4; ++i) {
                const idx = base + i;
                if (tt_key_lo[idx] === p.key_lo && tt_key_hi[idx] === p.key_hi && tt_depths[idx] >= 0) {
                    tt_move = tt_moves[idx];
                    tte_score = tt_scores[idx];
                    tte_depth = tt_depths[idx];
                    tte_flag = tt_flags[idx];
                    tt_hit = true;
                    break;
                }
            }
        }

        if (tt_hit && !pv && tte_depth >= depth) {
            const s = tt_from(tte_score, ply);
            if (tte_flag === TT_EXACT) return s;
            if (tte_flag === TT_LOWER && s >= beta) return s;
            if (tte_flag === TT_UPPER && s <= alpha) return s;
        }

        const side = p.side;
        const opp = side ^ 1;
        const static_score = evaluate(p);

        // Reverse futility pruning (skip if opponent has a pawn 1 rank from winning)
        const opp_threat = side === WHITE
            ? (p.pawns_lo[BLACK] & RANK_2_LO) !== 0
            : (p.pawns_hi[WHITE] & RANK_7_HI) !== 0;
        if (!pv && depth <= 4 && Math.abs(beta) < MATE - 1000 && !opp_threat && static_score - 220 * depth >= beta) {
            return static_score;
        }

        // Null-move pruning
        if (
            !pv && allow_null && depth >= 3 && static_score >= beta &&
            Math.abs(beta) < MATE - 1000 && p.pawn_count[side] >= 3
        ) {
            const saved = p.hist_size;
            p.hist_size = 0;
            const R = 3 + Math.trunc(depth / 6) + Math.min(Math.trunc((static_score - beta) / 250), 2);
            p.side ^= 1;
            p.key_lo ^= zob_side_lo;
            p.key_hi ^= zob_side_hi;
            const score = -search(p, Math.max(0, depth - 1 - R), -beta, -beta + 1, ply + 1, false);
            p.side ^= 1;
            p.key_lo ^= zob_side_lo;
            p.key_hi ^= zob_side_hi;
            p.hist_size = saved;
            if (stop_flag) return 0;
            if (score >= beta) return score >= MATE - 1000 ? beta : score;
        }

        const moves = move_buf[ply];
        const scores = score_buf[ply];
        const tried = tried_buf[ply];
        const u = undo_buf[ply];

        const n = generate_moves(p, moves);
        if (n === 0) return -MATE + ply;

        for (let i = 0; i < n; ++i) {
            scores[i] = score_move(p, moves[i], tt_move, ply);
        }

        let best = -MATE;
        const orig_alpha = alpha;
        let legal = 0;
        let best_move = moves[0];
        let tried_count = 0;

        for (let i = 0; i < n; ++i) {
            let bi = i;
            for (let j = i + 1; j < n; ++j) {
                if (scores[j] > scores[bi]) bi = j;
            }
            const tm = moves[i]; moves[i] = moves[bi]; moves[bi] = tm;
            const ts = scores[i]; scores[i] = scores[bi]; scores[bi] = ts;

            const m = moves[i];
            const f = move_from(m);
            const t = move_to(m);

            // Evaluate move properties BEFORE make_move flips p.side!
            const quiet = (move_flags(m) & MF_CAP) === 0;
            const passed = is_passed_push(p, m);
            const push = advance(side, t);
            const see = (!pv && depth <= 5 && quiet && !passed && push < 5 && legal > 0) ? see_sign(p, m) : 0;

            if (!pv && depth <= 5 && quiet && !passed && push < 5 && see < 0 && legal > 0) continue;
            if (
                !pv && depth <= 3 && legal > 0 && Math.abs(alpha) < MATE - 1000 &&
                quiet && !passed && push < 4 && static_score + 220 * depth <= alpha
            ) {
                continue;
            }
            if (!pv && depth <= 4 && legal >= LMP[depth] && best > -MATE + 1000 && quiet && !passed && push < 5) {
                continue;
            }

            let nd = depth - 1;
            if (passed && push === 5 && nd < MAX_PLY - 1) nd++;

            let r = 0;
            if (quiet && depth >= 3 && legal >= 1) {
                r = lmr_table[Math.min(depth, MAX_PLY - 1)][Math.min(legal + 1, MAX_MOVES - 1)];
                if (pv) r--;
                if (is_sideways(m)) {
                    const en_lo = p.pawns_lo[opp];
                    const en_hi = p.pawns_hi[opp];
                    const escape = ((en_lo & orig_lo[opp][f]) | (en_hi & orig_hi[opp][f])) !== 0;
                    const enemy_passed = ((en_lo & cone_lo[opp][t]) | (en_hi & cone_hi[opp][t])) !== 0;
                    const new_attack = ((fwd_atk_lo[side][t] & en_lo) | (fwd_atk_hi[side][t] & en_hi)) !== 0;
                    if (!escape && !enemy_passed && !new_attack) r++;
                }
                if (passed || push >= 5) r -= 2;
                if (m === killers[ply][0] || m === killers[ply][1]) r--;
                const hval = clamp(history_table[hist_idx(side, f, t)], -32000, 32000);
                r -= Math.trunc(hval / 12000);
                r = clamp(r, 0, Math.max(0, nd - 1));
            }

            p.make_generated_move(m, u);
            legal++;
            prev_from_ply[ply] = f;
            prev_to_ply[ply] = t;

            let score;
            if (p.terminal_win()) {
                score = MATE - ply;
            } else if (legal === 1) {
                score = -search(p, nd, -beta, -alpha, ply + 1);
            } else {
                score = -search(p, nd - r, -alpha - 1, -alpha, ply + 1);
                if (score > alpha && r > 0) score = -search(p, nd, -alpha - 1, -alpha, ply + 1);
                if (score > alpha && score < beta) score = -search(p, nd, -beta, -alpha, ply + 1);
            }

            p.undo_move(m, u);
            if (stop_flag) return 0;

            if (score > best) {
                best = score;
                best_move = m;
            }
            if (score > alpha) alpha = score;
            if (score >= beta) {
                if (quiet) {
                    const bonus = depth * depth;
                    for (let k = 0; k < tried_count; ++k) {
                        const qm = tried[k];
                        const idx = hist_idx(side, move_from(qm), move_to(qm));
                        history_table[idx] = clamp_history(history_table[idx] - bonus);
                    }
                    if (killers[ply][0] !== m) {
                        killers[ply][1] = killers[ply][0];
                        killers[ply][0] = m;
                    }
                    const idx = hist_idx(side, f, t);
                    history_table[idx] = clamp_history(history_table[idx] + bonus);
                    if (ply > 0) {
                        countermove[hist_idx(opp, prev_from_ply[ply - 1], prev_to_ply[ply - 1])] = m;
                    }
                }
                break;
            }
            if (quiet) tried[tried_count++] = m;
        }

        if (p.repetition_count() < 2 && tt_size > 0) {
            const base = ((p.key_lo & tt_mask) >>> 0) * 4;
            let rep = base;
            for (let i = 0; i < 4; ++i) {
                const idx = base + i;
                if (
                    (tt_key_lo[idx] === 0 && tt_key_hi[idx] === 0) ||
                    (tt_key_lo[idx] === p.key_lo && tt_key_hi[idx] === p.key_hi) ||
                    (tt_ages[idx] !== tt_generation && tt_depths[idx] <= depth)
                ) {
                    rep = idx;
                    break;
                }
            }
            if (tt_ages[rep] === tt_generation && tt_depths[rep] > depth) {
                for (let i = 0; i < 4; ++i) {
                    const idx = base + i;
                    if (tt_depths[idx] < tt_depths[rep]) rep = idx;
                }
            }
            tt_key_lo[rep] = p.key_lo;
            tt_key_hi[rep] = p.key_hi;
            tt_moves[rep] = best_move;
            tt_scores[rep] = tt_to(best, ply);
            tt_depths[rep] = Math.min(depth, 127);
            tt_ages[rep] = tt_generation;
            tt_flags[rep] = best <= orig_alpha ? TT_UPPER : (best >= beta ? TT_LOWER : TT_EXACT);
        }

        return best;
    }

    function search_root(p, depth, alpha, beta, root_scores = null) {
        const moves = move_buf[0];
        const scores = score_buf[0];
        const u = undo_buf[0];
        const n = generate_moves(p, moves);
        if (n === 0) return { move: MOVE_NONE, score: -MATE };

        for (let i = 0; i < n; ++i) scores[i] = score_move(p, moves[i], previous_root_move, 0);

        let best = -MATE;
        let best_move = moves[0];
        let first = true;

        for (let i = 0; i < n; ++i) {
            let bi = i;
            for (let j = i + 1; j < n; ++j) {
                if (scores[j] > scores[bi]) bi = j;
            }
            const tm = moves[i]; moves[i] = moves[bi]; moves[bi] = tm;
            const ts = scores[i]; scores[i] = scores[bi]; scores[bi] = ts;

            const m = moves[i];
            p.make_generated_move(m, u);
            prev_from_ply[0] = move_from(m);
            prev_to_ply[0] = move_to(m);

            let score;
            if (p.terminal_win()) {
                score = MATE;
            } else if (first) {
                score = -search(p, depth - 1, -beta, -alpha, 1);
                first = false;
            } else {
                score = -search(p, depth - 1, -alpha - 1, -alpha, 1);
                if (score > alpha && score < beta) {
                    score = -search(p, depth - 1, -beta, -alpha, 1);
                }
            }

            p.undo_move(m, u);
            if (stop_flag) return { move: MOVE_NONE, score: best };
            if (score > best) {
                best = score;
                best_move = m;
            }
            if (score > alpha) alpha = score;
            if (root_scores) root_scores.push([m, score]);
            if (score >= beta) break;
        }

        return { move: best_move, score: best };
    }

    function move_to_uci(m) {
        if (m === MOVE_NONE) return '0000';
        const f = move_from(m);
        const t = move_to(m);
        return (
            String.fromCharCode(97 + (f & 7)) +
            String.fromCharCode(49 + (f >> 3)) +
            String.fromCharCode(97 + (t & 7)) +
            String.fromCharCode(49 + (t >> 3))
        );
    }

    function uci_to_move(p, s) {
        if (!s || s.length < 4) return MOVE_NONE;
        const f = (s.charCodeAt(1) - 49) * 8 + (s.charCodeAt(0) - 97);
        const t = (s.charCodeAt(3) - 49) * 8 + (s.charCodeAt(2) - 97);
        const n = generate_moves(p, scratch_moves);
        for (let i = 0; i < n; ++i) {
            if (move_from(scratch_moves[i]) === f && move_to(scratch_moves[i]) === t) {
                return scratch_moves[i];
            }
        }
        return MOVE_NONE;
    }

    function legal_tt_move(p) {
        if (tt_size === 0) return MOVE_NONE;
        const base = ((p.key_lo & tt_mask) >>> 0) * 4;
        for (let i = 0; i < 4; ++i) {
            const idx = base + i;
            if (tt_key_lo[idx] === p.key_lo && tt_key_hi[idx] === p.key_hi && tt_moves[idx] !== MOVE_NONE) {
                return tt_moves[idx];
            }
        }
        return MOVE_NONE;
    }

    function build_pv(first, max_plies) {
        const p = root_position.clone();
        let m = first;
        const pv = [];
        const limit = Math.min(max_plies, MAX_PLY - 1);
        for (let ply = 0; ply < limit && m !== MOVE_NONE; ++ply) {
            pv.push(move_to_uci(m));
            if (!p.make_move(m, scratch_undo) || p.terminal_win()) break;
            m = legal_tt_move(p);
        }
        return pv.join(' ');
    }

    function emit_search_info(multipv = 1, pv_override = null) {
        const pv = pv_override !== null ? pv_override : build_pv(current_root_move, Math.max(1, current_depth));
        const ms = Math.floor(performance.now() - start_time);
        const nps = Math.floor((nodes * 1000) / Math.max(1, ms));
        let info = `info depth ${current_depth} seldepth ${selective_depth} multipv ${multipv}`;
        if (Math.abs(current_score) > MATE - 1000) {
            let mate = Math.trunc((MATE - Math.abs(current_score) + 1) / 2);
            if (current_score < 0) mate = -mate;
            info += ` score mate ${mate}`;
        } else {
            info += ` score cp ${current_score}`;
        }
        info += ` nodes ${nodes} time ${ms} nps ${nps}`;
        if (pv.length > 0) info += ` pv ${pv}`;
        emit_line(info);
    }

    function search_root_multipv(p, depth, multipv, lines) {
        const moves = move_buf[0];
        const scores = score_buf[0];
        const u = undo_buf[0];
        const n = generate_moves(p, moves);
        lines.length = 0;

        for (let i = 0; i < n; ++i) scores[i] = score_move(p, moves[i], previous_root_move, 0);

        for (let i = 0; i < n; ++i) {
            let bi = i;
            for (let j = i + 1; j < n; ++j) {
                if (scores[j] > scores[bi]) bi = j;
            }
            const tm = moves[i]; moves[i] = moves[bi]; moves[bi] = tm;
            const ts = scores[i]; scores[i] = scores[bi]; scores[bi] = ts;

            const m = moves[i];
            p.make_generated_move(m, u);
            prev_from_ply[0] = move_from(m);
            prev_to_ply[0] = move_to(m);

            let score;
            if (p.terminal_win()) {
                score = MATE;
            } else if (lines.length < multipv) {
                score = -search(p, depth - 1, -MATE, MATE, 1);
            } else {
                const threshold = lines[multipv - 1].score;
                score = -search(p, depth - 1, -threshold - 1, -threshold, 1);
                if (score <= threshold) {
                    p.undo_move(m, u);
                    continue;
                }
                score = -search(p, depth - 1, -MATE, -threshold, 1);
            }

            p.undo_move(m, u);
            if (stop_flag) return false;

            let pos = 0;
            while (pos < lines.length && lines[pos].score >= score) pos++;
            if (pos >= multipv) continue;

            lines.splice(pos, 0, { move: m, score, pv: build_pv(m, depth) });
            if (lines.length > multipv) lines.length = multipv;
        }
        return true;
    }

    function go(p, movetime_ms, max_depth, node_limit, multipv) {
        nodes = 0;
        start_time = performance.now();
        last_time_check = start_time;
        time_limit_ms = movetime_ms > 0 ? Math.max(movetime_ms, 20) : 0;
        use_time = movetime_ms > 0;
        max_nodes = node_limit;
        stop_flag = false;
        current_depth = 0;
        selective_depth = 0;
        current_score = 0;
        previous_root_move = MOVE_NONE;
        active_multipv = clamp(multipv, 1, MAX_MULTIPV);
        root_position = p.clone();

        for (let i = 0; i < MAX_PLY; ++i) killers[i].fill(0);
        history_table.fill(0);
        countermove.fill(0);
        tt_generation = (tt_generation + 1) & 63;

        const root_count = generate_moves(p, scratch_moves);
        let best = root_count ? scratch_moves[0] : MOVE_NONE;
        if (!root_count) {
            current_depth = 1;
            current_score = -MATE;
            emit_search_info(1);
            emit_line('bestmove 0000');
            return;
        }

        const max_d = max_depth > 0 ? max_depth : MAX_PLY - 1;
        let prev_score = 0;
        let final_scores = [];

        for (let d = 1; d <= max_d && !stop_flag; ++d) {
            current_depth = d;
            selective_depth = 0;
            let s = 0;
            let b = MOVE_NONE;
            const lines = [];

            if (active_multipv === 1) {
                const scores = [];
                let alpha = -MATE;
                let beta = MATE;
                const useAspiration = configured_opening === 0 && d >= 4;
                if (useAspiration) {
                    alpha = Math.max(-MATE, prev_score - 50);
                    beta = Math.min(MATE, prev_score + 50);
                }

                let res = search_root(p, d, alpha, beta, scores);
                if (useAspiration && !stop_flag && (res.score <= alpha || res.score >= beta)) {
                    scores.length = 0;
                    res = search_root(p, d, -MATE, MATE, scores);
                }
                b = res.move;
                s = res.score;
                if (!stop_flag) {
                    final_scores = scores;
                    best = b;
                    prev_score = s;
                }
            } else {
                if (!search_root_multipv(p, d, active_multipv, lines)) break;
                if (lines.length > 0) {
                    b = lines[0].move;
                    s = lines[0].score;
                }
            }

            if (stop_flag || b === MOVE_NONE) break;
            best = b;
            previous_root_move = best;
            prev_score = s;
            current_score = s;
            current_root_move = best;

            if (active_multipv === 1) {
                emit_search_info(1);
            } else {
                for (let i = 0; i < lines.length; ++i) {
                    current_score = lines[i].score;
                    emit_search_info(i + 1, lines[i].pv);
                }
                current_root_move = lines[0].move;
                current_score = lines[0].score;
            }

            // Stop early if forced mate is found
            if (Math.abs(s) > MATE - 1000) break;
        }

        if (
            active_multipv === 1 && !stop_flag && configured_opening > 0 &&
            position_plies <= 6 && prev_score > -MATE + 1000
        ) {
            const win = configured_opening;
            const tier = final_scores.filter(([, sc]) => sc >= prev_score - win);
            if (tier.length > 0) {
                let total = 0;
                const weights = tier.map(([, sc]) => {
                    const w = Math.max(1, win - (prev_score - sc) + 1);
                    total += w;
                    return w;
                });
                let choice = Math.floor(Math.random() * total);
                let chosen = 0;
                for (let i = 0; i < tier.length; ++i) {
                    chosen = i;
                    if (choice < weights[i]) break;
                    choice -= weights[i];
                }
                best = tier[chosen][0];
            }
        }

        stop_flag = true;
        emit_line('bestmove ' + move_to_uci(best));
    }

    init_tables();
    resize_tt(16);
    tt_clear();
    const pos = new Position();
    pos.set_start();

    function handleCommand(line) {
        const tokens = String(line).trim().split(/\s+/);
        const cmd = tokens[0];
        if (!cmd) return;

        if (cmd === 'uci') {
            emit_line('id name BCHESS-Engine 2.1');
            emit_line('id author BCHESS');
            emit_line('option name Hash type spin default 16 min 1 max 256');
            emit_line('option name Threads type spin default 1 min 1 max 16');
            emit_line('option name OpeningVariety type spin default 12 min 0 max 50');
            emit_line('option name MultiPV type spin default 1 min 1 max 3');
            emit_line('uciok');
        } else if (cmd === 'setoption') {
            const [, prefix, name, value_name, raw_val] = tokens;
            const value = parseInt(raw_val, 10);
            if (prefix === 'name' && value_name === 'value' && !Number.isNaN(value)) {
                if (name === 'Hash') {
                    resize_tt(value);
                    tt_clear();
                } else if (name === 'OpeningVariety') {
                    configured_opening = clamp(value, 0, 50);
                } else if (name === 'MultiPV') {
                    configured_multipv = clamp(value, 1, MAX_MULTIPV);
                }
            }
        } else if (cmd === 'isready') {
            emit_line('readyok');
        } else if (cmd === 'ucinewgame') {
            stop_flag = false;
            tt_generation = (tt_generation + 1) & 63;
            tt_clear();
            pos.set_start();
            position_plies = 0;
        } else if (cmd === 'position') {
            stop_flag = false;
            if (tokens[1] === 'startpos') {
                pos.set_start();
                position_plies = 0;
                if (tokens[2] === 'moves') {
                    for (let i = 3; i < tokens.length; ++i) {
                        const m = uci_to_move(pos, tokens[i]);
                        if (m === MOVE_NONE) break;
                        if (!pos.make_move(m, scratch_undo)) break;
                        position_plies++;
                    }
                }
            }
        } else if (cmd === 'go') {
            stop_flag = false;
            let movetime = 0;
            let depth = 0;
            let nodes_limit = 0;
            for (let i = 1; i < tokens.length; ++i) {
                if (tokens[i] === 'movetime' && i + 1 < tokens.length) {
                    movetime = parseInt(tokens[++i], 10) || 0;
                } else if (tokens[i] === 'depth' && i + 1 < tokens.length) {
                    depth = parseInt(tokens[++i], 10) || 0;
                } else if (tokens[i] === 'nodes' && i + 1 < tokens.length) {
                    nodes_limit = parseInt(tokens[++i], 10) || 0;
                } else if (tokens[i] === 'infinite') {
                    movetime = 0;
                }
            }
            go(pos.clone(), movetime, depth, nodes_limit, configured_multipv);
        } else if (cmd === 'stop') {
            stop_flag = true;
        } else if (cmd === 'quit') {
            stop_flag = true;
            if (isWorker) globalScope.close();
        }
    }

    if (isWorker) {
        globalScope.onmessage = (e) => handleCommand(e.data);
    } else {
        globalScope.BChessEngine = {
            send: handleCommand,
            onMessage(cb) { outputCallback = cb; },
        };
    }
})(typeof self !== 'undefined' ? self : window);
