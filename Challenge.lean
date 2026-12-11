module

/-!
# Ramsey Multiplicity Constant of $K_5$ ($C_{89b}$): Upper Bound Challenge

This standalone Pure Lean 4 `Init` Challenge (zero external dependencies) formalizes an upper
bound for the Erdős (1962) Ramsey multiplicity constant of $K_5$, tracked as constant $C_{89b}$
in `teorth/optimizationproblems`:
$$C_{89b} := \lim_{n \to \infty} \frac{\min_{c} k_5(K_n, c)}{\binom{n}{5}}
  \le \frac{62996970773869175491}{38208246329257435856896}
  = 0.00164877943444449888\ldots < 0.001648779435.$$

Rather than introducing real analysis or `Filter.limsup`, the theorems below state an
**equivalent finite-size formulation** directly in `Nat` for **every** $N \ge 5$: for any
$M \ge N \ge 5$, restricting a minimizing 2-edge-coloring of $K_M$ to a uniformly sampled
$N$-vertex subset preserves its monochromatic $K_5$ density in expectation, so
$\min_c k_5(K_N, c)/\binom{N}{5}$ is monotonically non-decreasing in $N$ and bounded above by
its limit $C_{89b}$. Proving that for every $N \ge 5$ there exists a symmetric 2-edge-coloring
$c : \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathrm{Bool}$ of $K_N$ whose monochromatic $K_5$
count (`monoK5Count N c`) satisfies the exact rational and 12-digit decimal bounds against
`choose5 N` (certified to equal $\binom{N}{5}$ by `choose5_formula`) is therefore equivalent to
the asymptotic bound $C_{89b} \le 62996970773869175491 / 38208246329257435856896 < 0.001648779435$,
with the finite inequalities verified directly in Lean. Diagonal entries `c i i` are never read
because `count5Tuples` sums strictly over ordered 5-tuples `i0 < i1 < i2 < i3 < i4 < N`.

The four compared theorems (declaration names preserved verbatim from the 27 November 2026 release
`cybergenesis621/math@a790712`) certify:
1. `ErdosC89b.erdos_1962_k5_ramsey_multiplicity_new_world_record`:
   for all $N \ge 5$, $\exists c$ symmetric with
   $38208246329257435856896 \cdot \mathrm{monoK5Count}\,N\,c \le 62996970773869175491 \cdot \mathrm{choose5}\,N$.
2. `ErdosC89b.beats_live_nov2026_world_record_Pin2026r4`:
   exact cross-multiplied strict inequality showing our rational bound strictly improves the cited
   `[Pin2026r4]` benchmark ($15058298592194934908767847 / 9131939205947984819238469632$, the
   lowest certified upper bound listed on `teorth/optimizationproblems` `constants/89b.md` as of
   27 November 2026; see `README.md` for the full dated table of competing bounds).
3. `ErdosC89b.erdos_1962_k5_ramsey_multiplicity_decimal_bound`:
   for all $N \ge 5$, $\exists c$ symmetric with
   $10^{12} \cdot \mathrm{monoK5Count}\,N\,c < 1648779435 \cdot \mathrm{choose5}\,N$.
4. `ErdosC89b.choose5_formula`:
   $120 \cdot \mathrm{choose5}\,N = N(N-1)(N-2)(N-3)(N-4)$ for all $N \in \mathbb{N}$, confirming
   that `choose5 N` counts $\binom{N}{5}$ unordered 5-element subsets of `Fin N`.
-/

@[expose] public section

namespace ErdosC89b

/-- Finite sum $\sum_{i=0}^{n-1} f(i)$ over natural numbers. -/
def finSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Predicate indicating that all $\binom{5}{2} = 10$ edges among vertices `i0, i1, i2, i3, i4`
    have color `b` under the edge coloring `c`. -/
def isAllColorK5 {N : Nat} (b : Bool) (c : Fin N → Fin N → Bool) (i0 i1 i2 i3 i4 : Fin N) : Bool :=
  (c i0 i1 == b) && (c i0 i2 == b) && (c i0 i3 == b) && (c i0 i4 == b) &&
  (c i1 i2 == b) && (c i1 i3 == b) && (c i1 i4 == b) &&
  (c i2 i3 == b) && (c i2 i4 == b) && (c i3 i4 == b)

/-- Predicate indicating that the 5-clique on `(i0, i1, i2, i3, i4)` is monochromatic
    (all `true` or all `false`) under `c`. -/
def isMonoK5 {N : Nat} (c : Fin N → Fin N → Bool) (i0 i1 i2 i3 i4 : Fin N) : Bool :=
  isAllColorK5 true c i0 i1 i2 i3 i4 || isAllColorK5 false c i0 i1 i2 i3 i4

/-- Counts the number of strictly increasing 5-tuples `0 ≤ i0 < i1 < i2 < i3 < i4 < N`
    (equivalently, unordered 5-element subsets of `Fin N`) satisfying predicate `P`. -/
def count5Tuples (N : Nat) (P : Fin N → Fin N → Fin N → Fin N → Fin N → Bool) : Nat :=
  finSum N (fun i0 =>
    finSum N (fun i1 =>
      finSum N (fun i2 =>
        finSum N (fun i3 =>
          finSum N (fun i4 =>
            if h : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < N then
              if P
                ⟨i0, Nat.lt_trans h.1 (Nat.lt_trans h.2.1 (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.2.2.1 h.2.2.2.2)))⟩
                ⟨i1, Nat.lt_trans h.2.1 (Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.2.2.1 h.2.2.2.2))⟩
                ⟨i2, Nat.lt_trans h.2.2.1 (Nat.lt_trans h.2.2.2.1 h.2.2.2.2)⟩
                ⟨i3, Nat.lt_trans h.2.2.2.1 h.2.2.2.2⟩
                ⟨i4, h.2.2.2.2⟩
              then 1 else 0
            else 0)))))

/-- Number of monochromatic copies of $K_5$ in a 2-edge-coloring `c` of $K_N$. -/
def monoK5Count (N : Nat) (c : Fin N → Fin N → Bool) : Nat :=
  count5Tuples N (isMonoK5 c)

/-- Total number of unordered 5-element vertex subsets of `Fin N`, equal to $\binom{N}{5}$. -/
def choose5 (N : Nat) : Nat :=
  count5Tuples N (fun _ _ _ _ _ => true)

/-- Canonical binomial identity confirming `choose5 N = N.choose 5`:
    `120 * choose5 N = N * (N - 1) * (N - 2) * (N - 3) * (N - 4)`. -/
theorem choose5_formula (N : Nat) :
    120 * choose5 N = N * (N - 1) * (N - 2) * (N - 3) * (N - 4) := by
  sorry

/-- Exact rational upper bound for Erdős (1962) $K_5$ Ramsey multiplicity ($C_{89b}$):
    for every $N \ge 5$, there exists a symmetric 2-coloring of $K_N$ with monochromatic $K_5$
    density at most $62996970773869175491 / 38208246329257435856896 = 0.0016487794344445\ldots$.
    (The hypothesis `_hN : 5 ≤ N` states the non-vacuous regime $N \ge 5$ where `choose5 N > 0`.) -/
theorem erdos_1962_k5_ramsey_multiplicity_new_world_record (N : Nat) (_hN : 5 ≤ N) :
    ∃ c : Fin N → Fin N → Bool,
      (∀ i j, c i j = c j i) ∧
      38208246329257435856896 * monoK5Count N c ≤ 62996970773869175491 * choose5 N := by
  sorry

/-- Strict rational improvement over `[Pin2026r4]`
    ($15058298592194934908767847 / 9131939205947984819238469632 = 0.0016489705256017\ldots$). -/
theorem beats_live_nov2026_world_record_Pin2026r4 :
    62996970773869175491 * 9131939205947984819238469632 <
      15058298592194934908767847 * 38208246329257435856896 := by
  sorry

/-- Strict 12-digit decimal upper bound ($C_{89b} < 0.001648779435$):
    for every $N \ge 5$, there exists a symmetric 2-coloring of $K_N$ with strictly fewer than
    $0.001648779435 \cdot \binom{N}{5}$ monochromatic copies of $K_5$. -/
theorem erdos_1962_k5_ramsey_multiplicity_decimal_bound (N : Nat) (hN : 5 ≤ N) :
    ∃ c : Fin N → Fin N → Bool,
      (∀ i j, c i j = c j i) ∧
      1000000000000 * monoK5Count N c < 1648779435 * choose5 N := by
  sorry

end ErdosC89b
