import Mathlib

/-!
# Endpoint and first-return weights, I: the two ends and their labels

Each of the two ends of a return records a label among `n` labels alike; the joint record lives on
`Fin n × Fin n`.

* The exchange of the two ends `P₁₂` represents the Born overlap: `Tr[P₁₂ (A ⊗ B)] = Tr(AB)`
  (`trace_swap_kronecker`), so `1 - Tr(ρσ) = Tr[(1 - P₁₂)(ρ ⊗ σ)]` for unit traces
  (`overlap_complement`). The projectors `|v⟩⟨v|` span all matrices (`single_eq_sum_projectors`), so the
  identity on product projectors fixes `P₁₂` (`eq_swap_of_projectors`); `P₁₂` is `-1` on antisymmetric
  joint inputs (`swap_mulVec_antisymm`).
* The effects for equal and unequal labels (`LabelTest`) are forced:
  `Π₊ = Σ_p |pp⟩⟨pp|`, `Π₋ = 1 - Π₊` (`LabelTest.plus_eq`, `LabelTest.minus_eq`).
* Their probabilities: `p₊(R) = Σ_p ⟨pp|R|pp⟩`, `p₊(ρ ⊗ σ) = Σ_p ρ_pp σ_pp`, `p₋ = 1 - p₊`
  (`trace_plus`, `trace_plus_kronecker`, `trace_minus`); two copies of `(|1⟩ + |2⟩)/√2` have overlap one
  and equal labels with probability one half (`two_copies`).
* For the unresolved end `T = (a/n) 1`: `Tr[Π₊ (T ⊗ T)] = a²/n`, `Tr[Π₋ (T ⊗ T)] = a²(1 - 1/n)`
  (`trace_plus_uniform`, `trace_minus_uniform`); `Tr Π₊ = n`, `Tr Π₋ = n² - n` (`trace_plusEffect`,
  `trace_minusEffect`); the correlated state `Σ_y |yy⟩⟨yy|/n` has the same marginals and never unequal
  labels (`correlated_marginal`, `trace_minus_correlated`).
* Distinguishing `n` records in dimension `N` needs `n ≤ N` (`records_le_dim`).
-/

namespace ClosedDescription.EndpointWeights

open Matrix
open scoped Kronecker ComplexOrder

/-! ## The exchange of the two ends -/

section Swap

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The exchange of the two ends, `P₁₂ |i, k⟩ = |k, i⟩`. -/
def swapOp (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem kron_apply' (A B : Matrix (Fin n) (Fin n) R) (p q : Fin n × Fin n) :
    (A ⊗ₖ B) p q = A p.1 q.1 * B p.2 q.2 := rfl

theorem sum_swap_mul (p : Fin n × Fin n) (Y : Fin n × Fin n → R) :
    ∑ q, swapOp n R p q * Y q = Y (p.2, p.1) := by
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp [swapOp]
  · intro q _ hq
    have h : ¬ (p.1 = q.2 ∧ p.2 = q.1) := fun h => hq (Prod.ext h.2.symm h.1.symm)
    simp [swapOp, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The exchange represents the overlap**: `Tr[P₁₂ (A ⊗ B)] = Tr(AB)`. -/
theorem trace_swap_kronecker (A B : Matrix (Fin n) (Fin n) R) :
    trace (swapOp n R * (A ⊗ₖ B)) = trace (A * B) := by
  have h1 : trace (swapOp n R * (A ⊗ₖ B)) = ∑ p : Fin n × Fin n, A p.2 p.1 * B p.1 p.2 := by
    simp only [trace, diag, mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_swap_mul p (fun q => (A ⊗ₖ B) q p), kron_apply']
  rw [h1, Fintype.sum_prod_type]
  simp only [trace, diag, mul_apply]
  rw [Finset.sum_comm]

/-- **`1 - p_ov = Tr[(1 - P₁₂)(ρ ⊗ σ)]`** for unit traces. -/
theorem overlap_complement (ρ σ : Matrix (Fin n) (Fin n) R) (hρ : trace ρ = 1)
    (hσ : trace σ = 1) :
    trace ((1 - swapOp n R) * (ρ ⊗ₖ σ)) = 1 - trace (ρ * σ) := by
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_kronecker, hρ, hσ, one_mul,
    trace_swap_kronecker]

/-- On antisymmetric joint inputs the exchange is `-1`. -/
theorem swap_mulVec_antisymm (x : Fin n × Fin n → R) (hx : ∀ i k, x (i, k) = -x (k, i)) :
    swapOp n R *ᵥ x = -x := by
  funext p
  simp only [mulVec, dotProduct, Pi.neg_apply]
  rw [sum_swap_mul p x, hx p.2 p.1]

end Swap

section Projectors

variable {n : ℕ}

/-- The polarization identity behind the next statement:
`¼ Σ_m iᵐ (x + iᵐ y) conj(u + iᵐ w) = x w̄` for real `u`, `w`. -/
theorem polarization_scalar (x y u w : ℂ) (hu : star u = u) (hw : star w = w) :
    ∑ m : Fin 4, (Complex.I ^ (m : ℕ) / 4) *
      ((x + Complex.I ^ (m : ℕ) * y) * star (u + Complex.I ^ (m : ℕ) * w)) = x * w := by
  rw [Fin.sum_univ_four]
  have e0 : Complex.I ^ ((0 : Fin 4) : ℕ) = 1 := by norm_num
  have e1 : Complex.I ^ ((1 : Fin 4) : ℕ) = Complex.I := by norm_num
  have e2 : Complex.I ^ ((2 : Fin 4) : ℕ) = -1 := by
    rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, Complex.I_sq]
  have e3 : Complex.I ^ ((3 : Fin 4) : ℕ) = -Complex.I := by
    rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_succ, Complex.I_sq]
    ring
  have hsI : star Complex.I = -Complex.I := Complex.conj_I
  rw [e0, e1, e2, e3]
  simp only [star_add, star_mul', hu, hw, star_one, star_neg, hsI, neg_neg]
  linear_combination (1 / 2 : ℂ) * (y * u - x * w) * Complex.I_sq

theorem star_single_apply (c d : Fin n) :
    star ((Pi.single c (1 : ℂ) : Fin n → ℂ) d) = (Pi.single c (1 : ℂ) : Fin n → ℂ) d := by
  by_cases h : d = c
  · subst h; simp
  · simp [Pi.single_apply, h]

/-- **The projectors span**: every matrix unit is a combination of the rank-one projectors
`|u⟩⟨u|`, `E_ij = ¼ Σ_m iᵐ |e_i + iᵐ e_j⟩⟨e_i + iᵐ e_j|`. -/
theorem single_eq_sum_projectors (i j : Fin n) :
    Matrix.single i j (1 : ℂ) =
      ∑ m : Fin 4, (Complex.I ^ (m : ℕ) / 4) •
        vecMulVec (Pi.single i 1 + Complex.I ^ (m : ℕ) • Pi.single j 1)
          (star (Pi.single i 1 + Complex.I ^ (m : ℕ) • Pi.single j 1)) := by
  ext a b
  have hk := polarization_scalar ((Pi.single i (1 : ℂ) : Fin n → ℂ) a)
    ((Pi.single j (1 : ℂ) : Fin n → ℂ) a) ((Pi.single i (1 : ℂ) : Fin n → ℂ) b)
    ((Pi.single j (1 : ℂ) : Fin n → ℂ) b) (star_single_apply i b) (star_single_apply j b)
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
    Pi.star_apply, smul_eq_mul]
  rw [hk]
  simp only [Matrix.single_apply, Pi.single_apply]
  by_cases h1 : a = i
  · subst h1
    by_cases h2 : b = j
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

theorem trace_single_mul_single (a b c d : Fin n) :
    trace (Matrix.single a b (1 : ℂ) * Matrix.single c d 1) = if b = c ∧ d = a then 1 else 0 := by
  simp only [trace, diag, mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases e1 : b = c
      · subst e1
        by_cases e2 : d = a
        · subst e2; simp
        · simp [e2, Ne.symm e2]
      · simp [e1, Ne.symm e1]
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The identity on product projectors fixes the exchange**: if `Tr[X (|v⟩⟨v| ⊗ |w⟩⟨w|)]` equals
`Tr(|v⟩⟨v| |w⟩⟨w|)` for all `v`, `w`, then `X = P₁₂`. -/
theorem eq_swap_of_projectors (X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (h : ∀ v w : Fin n → ℂ,
      trace (X * (vecMulVec v (star v) ⊗ₖ vecMulVec w (star w))) =
        trace (vecMulVec v (star v) * vecMulVec w (star w))) :
    X = swapOp n ℂ := by
  -- the identity extends to the matrix units, both sides being bilinear
  have hlin : ∀ a b c d : Fin n,
      trace (X * (Matrix.single a b (1 : ℂ) ⊗ₖ Matrix.single c d 1)) =
        trace (Matrix.single a b (1 : ℂ) * Matrix.single c d 1) := by
    intro a b c d
    rw [single_eq_sum_projectors a b, single_eq_sum_projectors c d]
    simp only [Fin.sum_univ_four, Matrix.add_kronecker, Matrix.kronecker_add,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, h]
  -- matrix units read off every entry
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  have h1 := hlin q1 p1 q2 p2
  have hl : trace (X * (Matrix.single q1 p1 (1 : ℂ) ⊗ₖ Matrix.single q2 p2 1)) =
      X (p1, p2) (q1, q2) := by
    simp only [trace, diag, mul_apply, kron_apply', Matrix.single_apply]
    rw [Finset.sum_eq_single (p1, p2), Finset.sum_eq_single (q1, q2)]
    · simp
    · intro r _ hr
      by_cases e1 : q1 = r.1
      · have e2 : q2 ≠ r.2 := fun e2 => hr (Prod.ext e1.symm e2.symm)
        simp [e1, e2]
      · simp [e1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases e1 : p1 = r.1
      · have e2 : p2 ≠ r.2 := fun e2 => hr (Prod.ext e1.symm e2.symm)
        simp [e1, e2]
      · simp [e1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hl, trace_single_mul_single] at h1
  rw [h1]
  rfl

end Projectors

/-! ## The effects for equal and unequal labels -/

section Effects

variable {n : ℕ}

/-- `Π₊ = Σ_p |pp⟩⟨pp|`. -/
def plusEffect (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.diagonal fun p => if p.1 = p.2 then 1 else 0

/-- **The thing studied at the two ends**: each end records a label; the effects for equal and
unequal labels are positive, add up to one, and are certain on equal, respectively unequal, label
pairs: `0 ≤ Π± ≤ 1`, `Π₊ + Π₋ = 1`, `⟨pq|Π₊|pq⟩ = δ_pq`, `⟨pq|Π₋|pq⟩ = 1 - δ_pq`. (`Π± ≤ 1` is
`Π∓ ≥ 0` with the sum.) -/
structure LabelTest (n : ℕ) where
  plus : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ
  minus : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ
  plus_nonneg : plus.PosSemidef
  minus_nonneg : minus.PosSemidef
  add_eq : plus + minus = 1
  plus_label : ∀ p q : Fin n, plus (p, q) (p, q) = if p = q then 1 else 0
  minus_label : ∀ p q : Fin n, minus (p, q) (p, q) = if p = q then 0 else 1

theorem form_single {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (y : ι) :
    star (Pi.single y (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single y 1) = A y y := by
  rw [mulVec_single_one]
  simp [dotProduct, Pi.single_apply, Matrix.col]

/-- A positive matrix with a zero diagonal entry has the whole column zero (a positive
effect with expectation zero on a unit vector has that vector in its kernel). -/
theorem col_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {y : ι} (hy : A y y = 0) (x : ι) : A x y = 0 := by
  have h0 : star (Pi.single y (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single y 1) = 0 := by
    rw [form_single, hy]
  have h1 := (hA.dotProduct_mulVec_zero_iff).1 h0
  have h2 := congrFun h1 x
  rw [mulVec_single_one] at h2
  simpa [Matrix.col] using h2

/-- **`Π₊` is forced**: `Π₊ = Σ_p |pp⟩⟨pp|`. -/
theorem LabelTest.plus_eq (T : LabelTest n) : T.plus = plusEffect n ℂ := by
  ext x y
  have hsum : ∀ a b, T.plus a b + T.minus a b = (1 : Matrix _ _ ℂ) a b := fun a b => by
    rw [← T.add_eq]; rfl
  by_cases hy : y.1 = y.2
  · -- equal labels: `Π₋` has a zero diagonal entry at `y`, so its column `y` vanishes
    have hm : T.minus y y = 0 := by
      have := T.minus_label y.1 y.2
      rw [if_pos hy] at this
      simpa using this
    have hcol := col_zero_of_diag_zero T.minus_nonneg hm x
    have hxy := hsum x y
    rw [hcol, add_zero] at hxy
    rw [hxy]
    by_cases hxy' : x = y
    · subst hxy'
      simp [plusEffect, hy]
    · simp [plusEffect, hxy', Matrix.one_apply_ne hxy']
  · -- unequal labels: `Π₊` has a zero diagonal entry at `y`
    have hp : T.plus y y = 0 := by
      have := T.plus_label y.1 y.2
      rw [if_neg hy] at this
      simpa using this
    rw [col_zero_of_diag_zero T.plus_nonneg hp x]
    by_cases hxy' : x = y
    · subst hxy'
      simp [plusEffect, hy]
    · simp [plusEffect, hxy']

/-- **`Π₋ = 1 - Π₊`**. -/
theorem LabelTest.minus_eq (T : LabelTest n) : T.minus = 1 - plusEffect n ℂ := by
  rw [← T.plus_eq, ← T.add_eq]
  abel

variable {R : Type*} [CommRing R]

theorem plusEffect_mul_apply (M : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (p q : Fin n × Fin n) :
    (plusEffect n R * M) p q = (if p.1 = p.2 then 1 else 0) * M p q := by
  rw [plusEffect, diagonal_mul]

/-- **`p₊(R) = Σ_p ⟨pp|R|pp⟩`**. -/
theorem trace_plus (M : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    trace (plusEffect n R * M) = ∑ p : Fin n, M (p, p) (p, p) := by
  simp only [trace, diag, plusEffect_mul_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`p₊(ρ ⊗ σ) = Σ_p ρ_pp σ_pp`**. -/
theorem trace_plus_kronecker (ρ σ : Matrix (Fin n) (Fin n) R) :
    trace (plusEffect n R * (ρ ⊗ₖ σ)) = ∑ p : Fin n, ρ p p * σ p p := by
  rw [trace_plus]
  rfl

/-- **`p₋ = 1 - p₊`** for a joint state of unit trace. -/
theorem trace_minus (M : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (hM : trace M = 1) :
    trace ((1 - plusEffect n R) * M) = 1 - trace (plusEffect n R * M) := by
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hM]

/-- `Tr Π₊ = n`: among the `n²` ordered pairs of labels, `n` are equal. -/
theorem trace_plusEffect : trace (plusEffect n R) = n := by
  have h := trace_plus (R := R) (n := n) 1
  rw [Matrix.mul_one] at h
  rw [h]
  simp

/-- `Tr Π₋ = n² - n`. -/
theorem trace_minusEffect : trace (1 - plusEffect n R) = (n : R) ^ 2 - n := by
  rw [trace_sub, trace_plusEffect, trace_one, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- The state of an unresolved end with return modulus `a` among `n` labels: `T = (a/n) 1`. -/
noncomputable def uniformEnd (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ := (a / n) • 1

theorem uniformEnd_kron_apply (a : ℝ) (p q : Fin n × Fin n) :
    (uniformEnd n a ⊗ₖ uniformEnd n a) p q = (if p = q then (a / n) ^ 2 else 0) := by
  rw [kron_apply']
  simp only [uniformEnd, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have : p = q := Prod.ext h1 h2
    simp [h1, h2, this, sq]
  · have : p ≠ q := fun h => h2 (congrArg Prod.snd h)
    simp [h2, this]
  · have : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    simp [h1, this]
  · have : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    simp [h1, this]

/-- **`Tr[Π₊ (T ⊗ T)] = a²/n`**. -/
theorem trace_plus_uniform (hn : n ≠ 0) (a : ℝ) :
    trace (plusEffect n ℝ * (uniformEnd n a ⊗ₖ uniformEnd n a)) = a ^ 2 / n := by
  rw [trace_plus]
  simp only [uniformEnd_kron_apply, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- **`Tr[Π₋ (T ⊗ T)] = a²(1 - 1/n)`**. -/
theorem trace_minus_uniform (hn : n ≠ 0) (a : ℝ) :
    trace ((1 - plusEffect n ℝ) * (uniformEnd n a ⊗ₖ uniformEnd n a)) = a ^ 2 * (1 - 1 / n) := by
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_plus_uniform hn, trace_kronecker]
  simp only [uniformEnd, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  try ring

/-- Two copies of `(|1⟩ + |2⟩)/√2`: the overlap is one and the labels are equal with probability
one half. -/
theorem two_copies :
    let v : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2
    let ρ := vecMulVec v v
    trace (ρ * ρ) = 1 ∧ trace (plusEffect 2 ℝ * (ρ ⊗ₖ ρ)) = 1 / 2 := by
  intro v ρ
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hρ : ∀ i j, ρ i j = 1 / 2 := fun i j => h2
  constructor
  · simp only [trace, diag, mul_apply, hρ, Fin.sum_univ_two]
    norm_num
  · rw [trace_plus_kronecker]
    simp only [hρ, Fin.sum_univ_two]
    norm_num

/-- The correlated state `Σ_y |yy⟩⟨yy|/n`. -/
noncomputable def correlated (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 / (n : ℝ)) • plusEffect n ℝ

/-- Its marginal at either end is `1/n` times the identity. -/
theorem correlated_marginal (i j : Fin n) :
    ∑ q : Fin n, correlated n (i, q) (j, q) = if i = j then 1 / (n : ℝ) else 0 := by
  simp only [correlated, plusEffect, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun q _ => ?_
    have : ((i, q) : Fin n × Fin n) ≠ (j, q) := fun h => hij (congrArg Prod.fst h)
    simp [this]

/-- It never gives unequal labels. -/
theorem trace_minus_correlated : trace ((1 - plusEffect n ℝ) * correlated n) = 0 := by
  have hpp : plusEffect n ℝ * plusEffect n ℝ = plusEffect n ℝ := by
    rw [plusEffect, diagonal_mul_diagonal]
    congr 1
    funext p
    split_ifs <;> simp
  rw [correlated, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, hpp, sub_self, smul_zero,
    trace_zero]

end Effects

/-! ## Distinguishing `n` records in dimension `N` -/

/-- **`n ≤ Σ_j Tr E_j ≤ Tr 1 = N`**: `n` effects, together at most the identity, each certain on a
state of its own, need `n ≤ N`. -/
theorem records_le_dim {N n : ℕ} (E : Fin n → Matrix (Fin N) (Fin N) ℂ)
    (hE : ∀ j, (E j).PosSemidef) (hsum : (1 - ∑ j, E j).PosSemidef)
    (ψ : Fin n → Fin N → ℂ) (hψ : ∀ j, star (ψ j) ⬝ᵥ ψ j = 1)
    (heig : ∀ j, E j *ᵥ ψ j = ψ j) : n ≤ N := by
  -- each trace is at least one: `Tr E = ⟨ψ, E ψ⟩ + Tr[(1 - P) E (1 - P)]`, `P = |ψ⟩⟨ψ|`
  have hone : ∀ j, (1 : ℂ) ≤ trace (E j) := by
    intro j
    set P : Matrix (Fin N) (Fin N) ℂ := vecMulVec (ψ j) (star (ψ j)) with hP
    have hPP : P * P = P := by
      rw [hP, vecMulVec_mul_vecMulVec, hψ j, one_smul]
    have hPh : Pᴴ = P := by
      rw [hP, conjTranspose_vecMulVec, star_star]
    have hQh : (1 - P)ᴴ = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hPh]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hPP]
      abel
    have hpos := ((hE j).conjTranspose_mul_mul_same (1 - P)).trace_nonneg
    rw [hQh] at hpos
    have hEP : trace (E j * P) = 1 := by
      rw [hP, trace_mul_comm, vecMulVec_mul, trace_vecMulVec]
      have : star (ψ j) ᵥ* E j = star (E j *ᵥ ψ j) := by
        rw [star_mulVec, (hE j).isHermitian.eq]
      rw [this, heig j, dotProduct_comm, hψ j]
    have htr : trace ((1 - P) * E j * (1 - P)) = trace (E j) - 1 := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.sub_mul, Matrix.one_mul, trace_sub,
        trace_mul_comm P, hEP]
    rw [htr] at hpos
    exact sub_nonneg.1 hpos
  have hsum' : (∑ j, trace (E j)) ≤ (N : ℂ) := by
    have h := hsum.trace_nonneg
    rw [trace_sub, trace_one, Fintype.card_fin, trace_sum] at h
    exact sub_nonneg.1 h
  have hn : (n : ℂ) ≤ ∑ j, trace (E j) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hone j
    simpa using this
  have h := hn.trans hsum'
  have h' : (n : ℝ) ≤ (N : ℝ) := by
    rw [← Complex.real_le_real]
    push_cast
    exact h
  exact_mod_cast h'

end ClosedDescription.EndpointWeights
