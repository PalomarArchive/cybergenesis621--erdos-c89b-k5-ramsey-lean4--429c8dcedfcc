# Erdős (1962) $K_5$ Ramsey Multiplicity Constant ($C_{89b}$): Standalone Pure Lean 4 Proof

This standalone Lean 4 repository (zero external dependencies beyond Lean core `Init`) packages a complete, kernel-checked formal proof of an upper bound on the Erdős (1962) Ramsey multiplicity constant $C_{89b}$ of $K_5$:

$$C_{89b} := \lim_{n \to \infty} \frac{\min_{c} k_5(K_n, c)}{\binom{n}{5}} \le \frac{62996970773869175491}{38208246329257435856896} = 0.00164877943444449888\ldots < 0.001648779435,$$

strictly improving the cited `[Pin2026r4]` benchmark ($15058298592194934908767847 / 9131939205947984819238469632 = 0.0016489705256017\ldots$) by $-1.910911572138 \times 10^{-7}$.

## Finite-Size Formulation & Equivalence to the Asymptotic Bound

For any $M \ge N \ge 5$, restricting a minimizing 2-edge-coloring of $K_M$ to a uniformly sampled $N$-vertex subset preserves its monochromatic $K_5$ density in expectation. Hence $\min_c k_5(K_N, c)/\binom{N}{5}$ is monotonically non-decreasing in $N$ and bounded above by its limit $C_{89b}$. Proving that for every $N \ge 5$ there exists a symmetric 2-edge-coloring $c$ of $K_N$ achieving monochromatic $K_5$ density at most $B$ is therefore an **equivalent formulation** of $C_{89b} \le B$, with the finite cross-multiplied `Nat` inequalities proved directly in Lean without real analysis or `Filter.limsup`.

## Dated Benchmark Comparison (`teorth/optimizationproblems` `constants/89b.md`)

As of **27 November 2026** (original proof commit `cybergenesis621/math@a790712` and `teorth/optimizationproblems` PR `#425`) and remaining unchanged on `constants/89b.md` through **11 December 2026** (after PR `#689`), the competing upper bounds recorded on [`teorth/optimizationproblems` `constants/89b.md`](https://teorth.github.io/optimizationproblems/constants/89b.html) are:

| Upper Bound | Reference & Date | Notes |
| :--- | :--- | :--- |
| $1/512 \approx 0.001953$ | `[Erd1962]` (1962) | Uniform random 2-coloring |
| $0.001769$ | `[Tho1989]` (1989) | Orthogonal-geometry blow-ups |
| $0.001720$ | `[Tho1997]` (1997) | XOR graph-product blow-up |
| $2320651 \cdot 2^{-24} \cdot 3^{-4} < 0.001708$ | `[PPSS2024]` (2024) | 192-vertex Cayley blow-up (also proves $C_{89b} \ge 0.001524$) |
| $0.0016870052$ | `[SK2026]` (2026, `82a6e4d`) | 192-part projected-gradient step graphon |
| $2405659597/1427496763392 < 0.00168523$ | `[Pin2026]` (1 Nov 2026) | Symmetry-broken 192-part step graphon |
| $10014541091180996983/6058287395472553279488 < 0.001653032$ | `[Pin2026r3]` (3 Nov 2026) | 256-part 4-layer folded-Hamming step graphon |
| $15058298592194934908767847/9131939205947984819238469632 < 0.001648970526$ | `[Pin2026r4]` (3 Nov 2026) | 256-part binary Cayley step graphon on $\mathbb{F}_2^8$; lowest certified upper bound on `constants/89b.md` prior to `[Nutz2026]` |
| **$62996970773869175491/38208246329257435856896 < 0.001648779435$** | **This work (`[Nutz2026]`, 27 Nov 2026)** | **512-part Rank-2 bilinear non-Cayley balanced sign-refinement, Pure Lean 4 `Init` proof** |

*(Note: `constants/89b.md` also mentions an uncertified seminar announcement by Feinstein and Even-Zohar from RSA 2025 / Technion Jan 2026 for which no public certificate has been located. The theorem names `erdos_1962_k5_ramsey_multiplicity_new_world_record` and `beats_live_nov2026_world_record_Pin2026r4` are preserved verbatim from `cybergenesis621/math@a790712`; formally, the comparison theorem establishes a strict improvement over the cited `[Pin2026r4]` benchmark.)*

## Mathematical Construction

1. **Hidden bipartiteness of `[Pin2026r4]`:** All 16 fractional XOR offsets $z \in F \subset \mathbb{F}_2^8$ of `[Pin2026r4]` satisfy $\langle 73, z \rangle = 1 \pmod 2$, making the fractional subgraph strictly bipartite on $(V_0, V_1)$.
2. **Pure quartic $C_4$-frustration lift (`bipartite_sign_refinement_k5`):** Doubling from $256$ to $512$ parts via balanced sign-refinement
   $$W_{512} = \begin{pmatrix} W_0 + A & W_0 - A \\ W_0 - A & W_0 + A \end{pmatrix}$$
   annihilates every perturbation monomial of degrees $2, 3, 5, 6, 8, 10$, isolating a pure quartic $C_4$-frustration term.
3. **Rank-2 bilinear non-Cayley sign rule:** On $x \in V_0$, $y \in V_1$ with $x \oplus y \in F$,
   $$s(x, y) = (-1)^{\langle x, 142 \rangle \langle y, 135 \rangle \oplus \langle x, 9 \rangle \langle y, 9 \rangle}$$
   preserves $128$ exact $V_0$ gauge-translation automorphisms and yields the exact degree-$6$ rational polynomial
   $$f_{512}(p) = \frac{8704 - 5470 p + 4410 p^2 - 770 p^3 + 785 p^4 - 240 p^5 + 40 p^6}{2^{22}}.$$
   Evaluating at $p = 299/457$ (perturbation $a = 158/457$, edge entries in $\{0, 141/457, 1\}$) yields the certified fraction $62996970773869175491 / 38208246329257435856896 < 0.001648779435$.

## Compared Theorems (`Challenge.lean` / `Solution.lean`)

All four theorems are stated in [`Challenge.lean`](Challenge.lean) using only Lean core `Init` (`Nat`, `Fin`, `Bool`) and proved in [`ErdosC89b/Proof.lean`](ErdosC89b/Proof.lean) with zero `sorry`, zero `native_decide`, and standard axioms only:

| Theorem | Statement | Axioms |
| :--- | :--- | :--- |
| `ErdosC89b.erdos_1962_k5_ramsey_multiplicity_new_world_record` | $\forall N \ge 5,\; \exists c$ symmetric, $38208246329257435856896 \cdot \mathrm{monoK5Count}\,N\,c \le 62996970773869175491 \cdot \mathrm{choose5}\,N$ | `[propext, Quot.sound, Classical.choice]` |
| `ErdosC89b.beats_live_nov2026_world_record_Pin2026r4` | $62996970773869175491 \cdot 9131939205947984819238469632 < 15058298592194934908767847 \cdot 38208246329257435856896$ | none |
| `ErdosC89b.erdos_1962_k5_ramsey_multiplicity_decimal_bound` | $\forall N \ge 5,\; \exists c$ symmetric, $10^{12} \cdot \mathrm{monoK5Count}\,N\,c < 1648779435 \cdot \mathrm{choose5}\,N$ | `[propext, Quot.sound, Classical.choice]` |
| `ErdosC89b.choose5_formula` | $\forall N,\; 120 \cdot \mathrm{choose5}\,N = N(N-1)(N-2)(N-3)(N-4)$ | `[propext, Quot.sound]` |

## Provenance, Independent Replay & Scope

- **Original single-file release & companion note:** [`cybergenesis621/math`](https://github.com/cybergenesis621/math/tree/a79071215ee6698489da598fcafd4ebf7d978997/proofs/world-records/erdos-c89b-k5-ramsey) (commit `a79071215ee6698489da598fcafd4ebf7d978997`, companion note `papers/02_erdos_1962_k5_ramsey_c89b.md`, Zenodo DOI `10.5281/zenodo.24609497`). This repository packages that exact proof under Lean `v4.36.0`'s `module` system for Palomar Comparator verification.
- **Independent graphon-density replay:** J. SK (`@JeetuSK0808`) independently reconstructed the 512-part matrix from the formula and evaluated all $512^5$ ordered tuples modulo 6 primes via CRT without assuming symmetry (`teorth/optimizationproblems` [PR #425 comment](https://github.com/teorth/optimizationproblems/pull/425#issuecomment-7603406480) and [PR #689](https://github.com/teorth/optimizationproblems/pull/689)), reproducing `homK5_R512_total = 23050182450718221229053342864719740928` and the exact reduced fraction `62996970773869175491 / 38208246329257435856896` (that replay checked the step-graphon density only, not running Lean on the finite-$N$ averaging step).
- **Production & AI disclosure:** Witness search, algebraic reduction, Lean 4 formalization, and Palomar packaging used computer- and AI-assisted workflows (`nütz` and Antigravity / Gemini) directed and reviewed by `cybergenesis621`.
- **Scope & caveats:** This establishes a new upper bound for $C_{89b}$, not the exact value of the constant (which remains open in $[0.001524, 0.001648779435]$).

## License

Licensed under [Apache-2.0](LICENSE).
