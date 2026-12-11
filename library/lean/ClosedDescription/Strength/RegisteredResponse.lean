import Mathlib
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.History.Recurrence
import ClosedDescription.Strength.MarkedOpenResponse

/-!
# The registered response on the records

A record of a detection names the transition on which it lies and the state of each of the two ends: a pair
`(α, q)`, `α` a transition of the walk and `q ∈ Fin n × Fin n`. On the records the walk acts on the transition and
keeps the states, `P ⊗ 1`; a marked step carries the test of the states, `P_T ⊗ Y`, `Y = E (S ⊗ S)`, with
`S = (a/n) 1` the unresolved end and `E` the test of the two ends. The marked response of the walk on the records
is `X(z) ⊗ Y`, `X(z) = (1 - zP)⁻¹ (z P_T) (1 - zP)⁻¹` (`recordResponse`, `recordResponse_walk`). Between two ends
`j_A`, `j_B`, each taken in the state `q` and summed over the states (`betweenEnds`):

* the Kronecker product splits over any commutative ring,
  `Σ_q (j_B ⊗ e_q) · (X ⊗ Y)(j_A ⊗ e_q) = (j_B · X j_A) Tr Y` (`between_kron`); hence
  `betweenEnds = (j_B · X(z) j_A) Tr[E (S ⊗ S)]` (`betweenEnds_eq`);
* for a chain with unit row and column sums whose unit eigenvalue is simple, the double pole at `z = 1` has the
  coefficient `π (Σ j_B)(Σ j_A)/m`, `π = (|T|/m) Tr[E (S ⊗ S)]` the registered weight at the share of the marked
  transitions: `(1 - z)² betweenEnds → π (Σ j_B)(Σ j_A)/m` as `z → 1`, `z ≠ 1` (`registered_limit`); with a
  recurrence factor `c` the weight is `π c` (`registeredWeight_factor`, `registered_limit_factor`); for
  stationary ends, `j_A` uniform of total one and `j_B = 1`, what each end has of the uniform state is one and
  the coefficient is the registered weight itself (`stationary_ends`, `registered_limit_stationary`);
* on the traced chain of the `296` retained transitions (`registered_limit_retained`): the frame of two marked
  lines (the `60` transitions along `h`, `n = 10`, the test of equal states, `a = a(5)`) gives
  `weightTwo c = (27/3700) c` times `(Σ j_B)(Σ j_A)/296`; the frame of three marked lines (all `296`, `n = 8`,
  `a = a(3)`) gives `weightThree c = c/72` (`registered_limit_two`, `registered_limit_three`,
  `registered_limit_two_value`, `registered_limit_three_value`);
* two controls: without the test of the states (`E = 1`) the trace is `a²`, not `a²/n`
  (`trace_without_test`, `trace_without_test_ne`); with the empty mark the response on the records vanishes and
  the limit is zero (`betweenEnds_empty`, `registered_limit_empty`).

Thing: the records of a detection (the transition on which it lies, the state of each of the two ends), between two ends of the walk.
Unknown: the coefficient of the double pole of the marked response with the test of the states.
Uses: `MarkedOpenResponse` (`markOf`, `marked_open_limit`, `marked_open_limit_retained`, `response_empty_mark`, `retainedAlong`, `card_retainedAlong`); `EndpointWeights` (`onesM`, `Nmat`, `registeredWeight`, `uniformEnd`, `plusEffect`, `trace_plus_uniform`, `share`, `share_three`, `weightTwo`, `weightThree`, `weightTwo_eq`, `weightThree_eq`, `retModulus`, `Retained`, `traced`, `card_retained`); Mathlib (Kronecker products, traces, inverses, limits).
Gives: `between_kron` (1); `recordResponse`, `betweenEnds`, `betweenEnds_eq`, `recordResponse_walk` (2); `registered_limit` (3); `registeredWeight_factor`, `registered_limit_factor` (4); `stationary_ends`, `registered_limit_stationary` (5); `registered_limit_retained`, `registered_limit_two`, `registered_limit_three` (6); `trace_without_test`, `trace_without_test_ne`, `betweenEnds_empty`, `registered_limit_empty` (7); `registered_response` (8).
-/

namespace ClosedDescription.RegisteredResponse

open scoped Matrix Kronecker
open ClosedDescription.EndpointWeights

universe u v w

/-! ## The Kronecker product between two ends -/

section Kronecker

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq κ] {K : Type w} [CommRing K]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- An entry of a Kronecker product on the records: `(X ⊗ Y)_{(α,p),(β,p')} = X_{αβ} Y_{pp'}`. -/
theorem kron_entry (X : Matrix ι ι K) (Y : Matrix κ κ K) (r s : ι × κ) :
    (X ⊗ₖ Y) r s = X r.1 s.1 * Y r.2 s.2 := rfl

/-- On the records in the state `q`: `(X ⊗ Y)(j_A ⊗ e_q) = (X j_A) ⊗ (Y e_q)`. -/
theorem kron_mulVec_ends (X : Matrix ι ι K) (Y : Matrix κ κ K) (jA : ι → K) (q : κ) :
    (X ⊗ₖ Y) *ᵥ (fun r : ι × κ => jA r.1 * (if r.2 = q then 1 else 0)) =
      fun r => (X *ᵥ jA) r.1 * Y r.2 q := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single q]
  · rw [ite_eq_left rfl]
    ring
  · intro y _ hy
    rw [ite_eq_right hy]
    ring
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- **Statement 1: between two ends on the records.** With both ends in the state `q` and the states summed,
the Kronecker product splits into the response between the two ends on the transitions times the trace on the
states: `Σ_q (j_B ⊗ e_q) · (X ⊗ Y)(j_A ⊗ e_q) = (j_B · X j_A) Tr Y`, over any commutative ring. -/
theorem between_kron (X : Matrix ι ι K) (Y : Matrix κ κ K) (jA jB : ι → K) :
    ∑ q : κ, (fun r : ι × κ => jB r.1 * (if r.2 = q then 1 else 0)) ⬝ᵥ
      ((X ⊗ₖ Y) *ᵥ (fun r : ι × κ => jA r.1 * (if r.2 = q then 1 else 0))) =
      (jB ⬝ᵥ (X *ᵥ jA)) * Matrix.trace Y := by
  have hq : ∀ q : κ, (fun r : ι × κ => jB r.1 * (if r.2 = q then 1 else 0)) ⬝ᵥ
      ((X ⊗ₖ Y) *ᵥ (fun r : ι × κ => jA r.1 * (if r.2 = q then 1 else 0))) =
      (jB ⬝ᵥ (X *ᵥ jA)) * Y q q := by
    intro q
    rw [kron_mulVec_ends]
    simp only [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left rfl]
      ring
    · intro y _ hy
      rw [ite_eq_right hy]
      ring
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  rw [Finset.sum_congr rfl fun q _ => hq q]
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]

end Kronecker

/-! ## The records -/

section Records

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The record response**: one marked step between two resolvents on the transitions, `X(z)`, times the test
of the states of the two ends, `Y = E (S ⊗ S)`, `S = (a/n) 1`: `X(z) ⊗ Y` on the records. -/
noncomputable def recordResponse (P : Matrix ι ι ℝ) (T : Finset ι) (n : ℕ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a z : ℝ) :
    Matrix (ι × (Fin n × Fin n)) (ι × (Fin n × Fin n)) ℝ :=
  ((1 - z • P)⁻¹ * (z • (P * MarkedOpenResponse.markOf T)) * (1 - z • P)⁻¹) ⊗ₖ
    (E * (uniformEnd n a ⊗ₖ uniformEnd n a))

/-- **Between two ends on the records**: both ends taken in the state `q`, `j_A ⊗ e_q` and `j_B ⊗ e_q`, and the
states summed. -/
noncomputable def betweenEnds (P : Matrix ι ι ℝ) (T : Finset ι) (n : ℕ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a z : ℝ) (jA jB : ι → ℝ) : ℝ :=
  ∑ q : Fin n × Fin n, (fun r : ι × (Fin n × Fin n) => jB r.1 * (if r.2 = q then 1 else 0)) ⬝ᵥ
    (recordResponse P T n E a z *ᵥ (fun r : ι × (Fin n × Fin n) => jA r.1 * (if r.2 = q then 1 else 0)))

/-- **Statement 2: the response on the records.** Between two ends the record response is the marked response
between the two ends on the transitions times the trace of the test on the states of the two ends. -/
theorem betweenEnds_eq (P : Matrix ι ι ℝ) (T : Finset ι) (n : ℕ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a z : ℝ) (jA jB : ι → ℝ) :
    betweenEnds P T n E a z jA jB =
      (jB ⬝ᵥ (((1 - z • P)⁻¹ * (z • (P * MarkedOpenResponse.markOf T)) * (1 - z • P)⁻¹) *ᵥ jA)) *
        Matrix.trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a)) := by
  unfold betweenEnds recordResponse
  exact between_kron _ _ jA jB

/-- **The walk on the records** acts on the transition and keeps the states, `P ⊗ 1`; a marked step carries the
test of the states, `P_T ⊗ Y`. The record response is the marked response of this walk:
`((1 - z (P ⊗ 1))⁻¹ (z P_T ⊗ Y) (1 - z (P ⊗ 1))⁻¹ = X(z) ⊗ Y`. -/
theorem recordResponse_walk (P : Matrix ι ι ℝ) (T : Finset ι) (n : ℕ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a z : ℝ) :
    recordResponse P T n E a z =
      (1 - z • (P ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)))⁻¹ *
        (z • ((P * MarkedOpenResponse.markOf T) ⊗ₖ (E * (uniformEnd n a ⊗ₖ uniformEnd n a)))) *
        (1 - z • (P ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)))⁻¹ := by
  have e : (1 : Matrix (ι × (Fin n × Fin n)) (ι × (Fin n × Fin n)) ℝ) -
      z • (P ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)) =
      (1 - z • P) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq]
    by_cases hkl : k = l <;> by_cases hij : i = j <;> simp [hkl, hij]
  have h1 : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  unfold recordResponse
  rw [e, Matrix.inv_kronecker, h1, ← Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Statement 3: the registered weight is the coefficient of the double pole.** For a real chain with unit
row and column sums whose unit eigenvalue is simple, `(1 - z)² betweenEnds` tends, as `z → 1`, `z ≠ 1`, to the
registered weight at the share `|T|/m` of the marked transitions times what each end has of the uniform state,
`π (Σ j_B)(Σ j_A)/m`. -/
theorem registered_limit (P : Matrix ι ι ℝ) (hrow : P * onesM = onesM) (hcol : onesM * P = onesM)
    (hN1 : (Nmat P 1).det ≠ 0) (T : Finset ι) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (a : ℝ) (jA jB : ι → ℝ) :
    Filter.Tendsto (fun z : ℝ => (1 - z) ^ 2 * betweenEnds P T n E a z jA jB) (nhdsWithin 1 {1}ᶜ)
      (nhds (registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a 1 *
        ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)))) := by
  have hl := (MarkedOpenResponse.marked_open_limit P hrow hcol hN1 T jA jB).mul_const
    (Matrix.trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a)))
  have hf : (fun z : ℝ => (1 - z) ^ 2 * betweenEnds P T n E a z jA jB) =
      fun z : ℝ => (1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • P)⁻¹ * (z • (P * MarkedOpenResponse.markOf T)) *
        (1 - z • P)⁻¹) *ᵥ jA)) * Matrix.trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a)) := by
    funext z
    rw [betweenEnds_eq]
    ring
  have hw : registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a 1 *
      ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)) =
      (T.card : ℝ) / (Fintype.card ι : ℝ) * ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)) *
        Matrix.trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a)) := by
    unfold registeredWeight
    ring
  rw [hf, hw]
  exact hl

/-- The recurrence factor multiplies the registered weight: `π(s, n, E, a, c) = π(s, n, E, a, 1) c`. -/
theorem registeredWeight_factor (s : ℝ) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a c : ℝ) :
    registeredWeight s n E a c = registeredWeight s n E a 1 * c := by
  unfold registeredWeight
  ring

/-- **Statement 4: with a recurrence factor `c`.** `c (1 - z)² betweenEnds → π(|T|/m, n, E, a, c) (Σ j_B)(Σ j_A)/m`. -/
theorem registered_limit_factor (P : Matrix ι ι ℝ) (hrow : P * onesM = onesM) (hcol : onesM * P = onesM)
    (hN1 : (Nmat P 1).det ≠ 0) (T : Finset ι) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (a c : ℝ) (jA jB : ι → ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 * betweenEnds P T n E a z jA jB)) (nhdsWithin 1 {1}ᶜ)
      (nhds (registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a c *
        ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)))) := by
  have hl := (registered_limit P hrow hcol hN1 T n E a jA jB).const_mul c
  have hw : registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a c *
        ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ)) =
      c * (registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a 1 *
        ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ))) := by
    rw [registeredWeight_factor _ n E a c]
    ring
  rw [hw]
  exact hl

omit [DecidableEq ι] in
/-- **Statement 5 (the ends): stationary ends.** With `j_A = 1/m` on every transition (the uniform state, of
total one) and `j_B = 1`, what the two ends have of the uniform state is one: `(Σ j_B)(Σ j_A)/m = 1`. -/
theorem stationary_ends [Nonempty ι] :
    (∑ _i : ι, (1 : ℝ)) * (∑ _i : ι, 1 / (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) = 1 := by
  have hm : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs1 : (∑ _i : ι, (1 : ℝ)) = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hs2 : (∑ _i : ι, 1 / (Fintype.card ι : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hm]
  rw [hs1, hs2, mul_one, div_self hm]

/-- **Statement 5: for stationary ends the coefficient is the registered weight itself.** -/
theorem registered_limit_stationary [Nonempty ι] (P : Matrix ι ι ℝ) (hrow : P * onesM = onesM)
    (hcol : onesM * P = onesM) (hN1 : (Nmat P 1).det ≠ 0) (T : Finset ι) (n : ℕ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a c : ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
        betweenEnds P T n E a z (fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => 1)))
      (nhdsWithin 1 {1}ᶜ) (nhds (registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a c)) := by
  have hl := registered_limit_factor P hrow hcol hN1 T n E a c (fun _ => 1 / (Fintype.card ι : ℝ))
    (fun _ => 1)
  rw [stationary_ends (ι := ι), mul_one] at hl
  exact hl

/-- **Control: the empty mark.** With no marked transition the response on the records vanishes at every `z`. -/
theorem betweenEnds_empty (P : Matrix ι ι ℝ) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (a z : ℝ) (jA jB : ι → ℝ) : betweenEnds P ∅ n E a z jA jB = 0 := by
  rw [betweenEnds_eq, MarkedOpenResponse.response_empty_mark, Matrix.zero_mulVec, dotProduct_zero,
    zero_mul]

/-- **Statement 7, the empty mark: the limit is zero** (no hypothesis on the chain is needed). -/
theorem registered_limit_empty (P : Matrix ι ι ℝ) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (a c : ℝ) (jA jB : ι → ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 * betweenEnds P ∅ n E a z jA jB)) (nhdsWithin 1 {1}ᶜ)
      (nhds 0) := by
  have hf : (fun z : ℝ => c * ((1 - z) ^ 2 * betweenEnds P ∅ n E a z jA jB)) = fun _ => 0 := by
    funext z
    simp only [betweenEnds_empty, mul_zero]
  rw [hf]
  exact tendsto_const_nhds

end Records

/-! ## Without the test of the states -/

/-- **Statement 7, no test of the states**: with `E = 1` the trace is `Tr[S ⊗ S] = (Tr S)² = a²`. -/
theorem trace_without_test (n : ℕ) (hn : n ≠ 0) (a : ℝ) :
    Matrix.trace ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) * (uniformEnd n a ⊗ₖ uniformEnd n a)) =
      a ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ht : Matrix.trace (uniformEnd n a) = a := by
    simp only [uniformEnd, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  rw [Matrix.one_mul, Matrix.trace_kronecker, ht]
  ring

/-- Without the test of the states the trace is not `a²/n`: for `n ≥ 2` and `a ≠ 0` it differs from the trace
with the test of equal states (`trace_plus_uniform`). -/
theorem trace_without_test_ne (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : a ≠ 0) :
    Matrix.trace ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) * (uniformEnd n a ⊗ₖ uniformEnd n a)) ≠
      Matrix.trace (plusEffect n ℝ * (uniformEnd n a ⊗ₖ uniformEnd n a)) := by
  have hn0 : n ≠ 0 := by omega
  rw [trace_without_test n hn0 a, trace_plus_uniform hn0 a]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have ha2 : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))
  intro h0
  have h1 : a ^ 2 * n = a ^ 2 := by
    calc a ^ 2 * n = a ^ 2 / n * n := by rw [← h0]
      _ = a ^ 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hn2 (le_of_lt ha2)]

/-! ## The 296 retained transitions -/

/-- **Statement 4 on the traced chain of the `296` retained transitions** (from
`MarkedOpenResponse.marked_open_limit_retained`): for every mark `T`, every test `E` and every end state,
`c (1 - z)² betweenEnds → π(|T|/296, n, E, a, c) (Σ j_B)(Σ j_A)/296`. -/
theorem registered_limit_retained (h : Fin 5) (T : Finset (Retained h)) (n : ℕ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a c : ℝ) (jA jB : Retained h → ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
        betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) T n E a z jA jB))
      (nhdsWithin 1 {1}ᶜ)
      (nhds (registeredWeight ((T.card : ℝ) / 296) n E a c * ((∑ i, jB i) * (∑ i, jA i) / 296))) := by
  have hl := ((MarkedOpenResponse.marked_open_limit_retained h T jA jB).mul_const
    (Matrix.trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a)))).const_mul c
  have hf : (fun z : ℝ => c * ((1 - z) ^ 2 *
        betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) T n E a z jA jB)) =
      fun z : ℝ => c * ((1 - z) ^ 2 * (jB ⬝ᵥ (((1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹ *
        (z • ((traced h).map (Rat.cast : ℚ → ℝ) * MarkedOpenResponse.markOf T)) *
          (1 - z • (traced h).map (Rat.cast : ℚ → ℝ))⁻¹) *ᵥ jA)) *
        Matrix.trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a))) := by
    funext z
    rw [betweenEnds_eq]
    ring
  have hw : registeredWeight ((T.card : ℝ) / 296) n E a c * ((∑ i, jB i) * (∑ i, jA i) / 296) =
      c * ((T.card : ℝ) / 296 * ((∑ i, jB i) * (∑ i, jA i) / 296) *
        Matrix.trace (E * (uniformEnd n a ⊗ₖ uniformEnd n a))) := by
    unfold registeredWeight
    ring
  rw [hf, hw]
  exact hl

/-- **Statement 6, the frame of two marked lines.** The `60` retained transitions along `h` (the share
`60/296 = s₂`), `n = 10` states at each end, the test of equal states and the return modulus `a(5)`: the
coefficient of the double pole is `weightTwo c` times `(Σ j_B)(Σ j_A)/296`. -/
theorem registered_limit_two (h : Fin 5) (c : ℝ) (jA jB : Retained h → ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
        betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) (MarkedOpenResponse.retainedAlong h) 10
          (plusEffect 10 ℝ) (retModulus 5 Real.pi) z jA jB))
      (nhdsWithin 1 {1}ᶜ) (nhds (weightTwo c * ((∑ i, jB i) * (∑ i, jA i) / 296))) := by
  have hl := registered_limit_retained h (MarkedOpenResponse.retainedAlong h) 10 (plusEffect 10 ℝ)
    (retModulus 5 Real.pi) c jA jB
  have hs : ((MarkedOpenResponse.retainedAlong h).card : ℝ) / 296 = share 2 := by
    rw [MarkedOpenResponse.card_retainedAlong]
    norm_num [share]
  rw [hs] at hl
  unfold weightTwo
  exact hl

/-- **Statement 6, the frame of three marked lines.** All `296` retained transitions (the share `s₃ = 1`),
`n = 8`, the test of equal states and the return modulus `a(3)`: the coefficient is `weightThree c` times
`(Σ j_B)(Σ j_A)/296`. -/
theorem registered_limit_three (h : Fin 5) (c : ℝ) (jA jB : Retained h → ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
        betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) Finset.univ 8
          (plusEffect 8 ℝ) (retModulus 3 Real.pi) z jA jB))
      (nhdsWithin 1 {1}ᶜ) (nhds (weightThree c * ((∑ i, jB i) * (∑ i, jA i) / 296))) := by
  have hl := registered_limit_retained h Finset.univ 8 (plusEffect 8 ℝ) (retModulus 3 Real.pi) c jA jB
  have hs : ((Finset.univ : Finset (Retained h)).card : ℝ) / 296 = share 3 := by
    rw [Finset.card_univ, card_retained, share_three]
    norm_num
  rw [hs] at hl
  unfold weightThree
  exact hl

/-- The frame of two marked lines in numbers: `weightTwo c = (60/296)(9/250) c = (27/3700) c`. -/
theorem registered_limit_two_value (h : Fin 5) (c : ℝ) (jA jB : Retained h → ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
        betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) (MarkedOpenResponse.retainedAlong h) 10
          (plusEffect 10 ℝ) (retModulus 5 Real.pi) z jA jB))
      (nhdsWithin 1 {1}ᶜ) (nhds ((60 / 296) * (9 / 250) * c * ((∑ i, jB i) * (∑ i, jA i) / 296))) := by
  have hl := registered_limit_two h c jA jB
  rw [weightTwo_eq] at hl
  exact hl

/-- The frame of three marked lines in numbers: `weightThree c = c/72`. -/
theorem registered_limit_three_value (h : Fin 5) (c : ℝ) (jA jB : Retained h → ℝ) :
    Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
        betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) Finset.univ 8
          (plusEffect 8 ℝ) (retModulus 3 Real.pi) z jA jB))
      (nhdsWithin 1 {1}ᶜ) (nhds ((1 / 72) * c * ((∑ i, jB i) * (∑ i, jA i) / 296))) := by
  have hl := registered_limit_three h c jA jB
  rw [weightThree_eq] at hl
  exact hl

/-! ## The statements in one -/

/-- **Statement 8: the registered response**, statements 3, 4 and 6 in one theorem. -/
theorem registered_response :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ),
        P * onesM = onesM → onesM * P = onesM → (Nmat P 1).det ≠ 0 →
        ∀ (T : Finset ι) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a : ℝ) (jA jB : ι → ℝ),
        Filter.Tendsto (fun z : ℝ => (1 - z) ^ 2 * betweenEnds P T n E a z jA jB) (nhdsWithin 1 {1}ᶜ)
          (nhds (registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a 1 *
            ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ))))) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ),
        P * onesM = onesM → onesM * P = onesM → (Nmat P 1).det ≠ 0 →
        ∀ (T : Finset ι) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a c : ℝ)
          (jA jB : ι → ℝ),
        Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 * betweenEnds P T n E a z jA jB))
          (nhdsWithin 1 {1}ᶜ)
          (nhds (registeredWeight ((T.card : ℝ) / (Fintype.card ι : ℝ)) n E a c *
            ((∑ i, jB i) * (∑ i, jA i) / (Fintype.card ι : ℝ))))) ∧
    (∀ (h : Fin 5) (c : ℝ) (jA jB : Retained h → ℝ),
        Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
            betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) (MarkedOpenResponse.retainedAlong h) 10
              (plusEffect 10 ℝ) (retModulus 5 Real.pi) z jA jB))
          (nhdsWithin 1 {1}ᶜ) (nhds (weightTwo c * ((∑ i, jB i) * (∑ i, jA i) / 296)))) ∧
    (∀ (h : Fin 5) (c : ℝ) (jA jB : Retained h → ℝ),
        Filter.Tendsto (fun z : ℝ => c * ((1 - z) ^ 2 *
            betweenEnds ((traced h).map (Rat.cast : ℚ → ℝ)) Finset.univ 8
              (plusEffect 8 ℝ) (retModulus 3 Real.pi) z jA jB))
          (nhdsWithin 1 {1}ᶜ) (nhds (weightThree c * ((∑ i, jB i) * (∑ i, jA i) / 296)))) :=
  ⟨fun P hrow hcol hN1 T n E a jA jB => registered_limit P hrow hcol hN1 T n E a jA jB,
    fun P hrow hcol hN1 T n E a c jA jB => registered_limit_factor P hrow hcol hN1 T n E a c jA jB,
    fun h c jA jB => registered_limit_two h c jA jB,
    fun h c jA jB => registered_limit_three h c jA jB⟩

end ClosedDescription.RegisteredResponse
