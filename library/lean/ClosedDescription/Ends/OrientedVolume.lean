import Mathlib
import ClosedDescription.Ends.EndpointWeights.Frames

/-!
# The criterion is the oriented volume

A turn enters a point along the line `k` and leaves along `h`; the other three lines are `C`. Its frame tells
`h` and `k` from each other and from the lines of `C`, and it does not tell the lines of `C` from one
another. Of a set `J` of lines that it does not tell apart it distinguishes the oriented volume, the wedge of
the vectors `e_j`, `j ∈ J`. The components of the wedge of the images `M e_j` are the minors of `M` on the
columns `J` (`volumeComponent`); `M` fixes the oriented volume of `J` when the component at the rows `J` is
one and every other one vanishes (`FixesVolume`).

The library states that the reading on `J` is unchanged under a generator `X` by its criterion
(`FixesReading X J`: `X` maps the span `V_J` of the `e_j`, `j ∈ J`, into itself, and its trace on `V_J`
vanishes). This file proves that the criterion is the statement on the oriented volume.

* The span is kept (`exp_span_kept`): if `X` keeps `V_J`, so does `exp(θX)`, every component at rows
  `I ≠ J` vanishes, and the component at `J` is `exp(θ Tr(X|V_J))`. The block of a product on `J` is the
  product of the blocks (`submatrix_mul_of_keeps`), so the component at `J` is multiplicative in `θ`; with
  its derivative at `θ = 0` this fixes it. For `J` all lines it is `det exp(θX) = exp(θ Tr X)`
  (`det_exp_smul`).
* The first order (`first_order`): at `θ = 0` the component at `J` has the derivative `Tr(X|V_J)`, and the
  component at `J - {a} + {r}` (`a ∈ J`, `r ∉ J`) the derivative `ε X_ra`, with one sign `ε = ±1` for every
  `X`: `ε = (-1)^(p + q)`, `p` the position of `a` in `J` and `q` that of `r` in `J - {a} + {r}`; the
  permutation of the positions moves `p` to `q` and keeps the order of the others (`sign_of_moves`).
* **The criterion is the oriented volume** (`fixesReading_iff_fixesVolume`).
* The four spaces of generators on the three sets of a turn, and the transitions left unchanged, in the
  words of the oriented volume (`fixesVolume_turnSet_R3`, `fixesVolume_turnSet_R2_iff`,
  `not_fixesVolume_turnSet_R1`, `not_fixesVolume_turnSet_R0`; `mem_unchangedTurns_three_volume` to
  `mem_unchangedTurns_zero_volume`).

Thing: a set of lines that a frame does not tell apart, and a change of frame.
Unknown: when the change leaves the set unchanged.
Uses: `EndpointWeights.FixesReading`, `turnSet`, `R0`, `R1`, `R2`, `R3`, `fixes_turnSet_R3`,
`fixes_turnSet_R2_iff`, `not_fixes_turnSet_R1`, `not_fixes_turnSet_R0`, `unchangedTurns`,
`mem_unchangedTurns_three` to `mem_unchangedTurns_zero`; Mathlib (the matrix exponential and its derivative,
block triangular matrices, determinants).
Gives: `volumeComponent`, `FixesVolume`; `exp_span_kept` (1); `first_order` (2);
`fixesReading_iff_fixesVolume` (3); `fixesVolume_turnSet_R3`, `fixesVolume_turnSet_R2_iff`,
`not_fixesVolume_turnSet_R1`, `not_fixesVolume_turnSet_R0` (4); `mem_unchangedTurns_three_volume`,
`mem_unchangedTurns_two_volume`, `mem_unchangedTurns_one_volume`, `mem_unchangedTurns_zero_volume` (5).
-/

namespace ClosedDescription.EndpointWeights

open Matrix Finset

noncomputable section

/-! ## The oriented volume -/

/-- The minor of `M` on the rows `I` and the columns `J` (`I.card = J.card`), both in increasing order. -/
def volumeComponent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (I J : Finset (Fin n))
    (h : I.card = J.card) : ℂ :=
  (M.submatrix (I.orderEmbOfFin h) (J.orderEmbOfFin rfl)).det

/-- **The oriented volume of `J` is fixed by `M`**: the wedge of the vectors `M e_j` (`j ∈ J`) is the wedge of
the `e_j`: its component at the rows `J` is one and every other component vanishes. -/
def FixesVolume {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n)) : Prop :=
  ∀ (I : Finset (Fin n)) (h : I.card = J.card), volumeComponent M I J h = if I = J then 1 else 0

/-! ## Blocks -/

/-- A sum over the positions of `J`, read through the increasing order of `J`, is the sum over `J`. -/
theorem sum_orderEmbOfFin {n : ℕ} (J : Finset (Fin n)) (f : Fin n → ℂ) :
    ∑ i : Fin J.card, f (J.orderEmbOfFin rfl i) = ∑ j ∈ J, f j := by
  have h1 : ∑ j ∈ J, f j = ∑ x : J, f x := (Finset.sum_coe_sort (s := J) (f := f)).symm
  rw [h1]
  exact Fintype.sum_equiv (J.orderIsoOfFin rfl).toEquiv _ _ (fun i => rfl)

/-- The block on `J` of a product is the product of the blocks when the second factor keeps `V_J`. -/
theorem submatrix_mul_of_keeps {n : ℕ} {J : Finset (Fin n)} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j ∈ J, ∀ r ∉ J, B r j = 0) :
    (A * B).submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) =
      A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) *
        B.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsub : ∑ k ∈ J, A (J.orderEmbOfFin rfl x) k * B k (J.orderEmbOfFin rfl y) =
      ∑ k, A (J.orderEmbOfFin rfl x) k * B k (J.orderEmbOfFin rfl y) :=
    Finset.sum_subset (Finset.subset_univ J) fun k _ hk => by
      rw [hB _ (J.orderEmbOfFin_mem rfl y) k hk, mul_zero]
  rw [← hsub]
  exact (sum_orderEmbOfFin J fun k => A (J.orderEmbOfFin rfl x) k * B k (J.orderEmbOfFin rfl y)).symm

/-- The order that puts the lines of `J` before the other lines. -/
def spanOrder {n : ℕ} (J : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ J then 0 else 1

/-- A matrix keeps `V_J` exactly when it is block triangular for the order `J` before the other lines. -/
theorem blockTriangular_iff_keeps {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n)) :
    M.BlockTriangular (spanOrder J) ↔ ∀ j ∈ J, ∀ r ∉ J, M r j = 0 := by
  constructor
  · intro hM j hj r hr
    exact hM (by simp [spanOrder, hj, hr])
  · intro hM
    refine fun i j hij => ?_
    by_cases hj : j ∈ J
    · by_cases hi : i ∈ J
      · simp [spanOrder, hi, hj] at hij
      · exact hM j hj i hi
    · by_cases hi : i ∈ J
      · simp [spanOrder, hi, hj] at hij
      · simp [spanOrder, hi, hj] at hij

/-! ## The span is kept -/

/-- **(1 i)** If `X` keeps `V_J`, so does `exp(θX)`. -/
theorem exp_keepsSpan {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} {J : Finset (Fin n)}
    (hX : ∀ j ∈ J, ∀ r ∉ J, X r j = 0) (θ : ℝ) :
    ∀ j ∈ J, ∀ r ∉ J, NormedSpace.exp ((θ : ℂ) • X) r j = 0 := by
  have h1 : ((θ : ℂ) • X).BlockTriangular (spanOrder J) := by
    rw [blockTriangular_iff_keeps]
    intro j hj r hr
    simp [hX j hj r hr]
  exact (blockTriangular_iff_keeps _ J).1 h1.exp

/-- **(1 ii)** If `X` keeps `V_J`, the component of the oriented volume of `J` under `exp(θX)` at rows
`I ≠ J` vanishes. -/
theorem volumeComponent_exp_of_ne {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} {J : Finset (Fin n)}
    (hX : ∀ j ∈ J, ∀ r ∉ J, X r j = 0) (θ : ℝ) {I : Finset (Fin n)} (hI : I ≠ J)
    (h : I.card = J.card) : volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) I J h = 0 := by
  obtain ⟨r, hrI, hrJ⟩ : ∃ r ∈ I, r ∉ J := by
    by_contra hcon
    push Not at hcon
    exact hI (Finset.eq_of_subset_of_card_le hcon (le_of_eq h.symm))
  have hrx : I.orderEmbOfFin h ((I.orderIsoOfFin h).symm ⟨r, hrI⟩) = r := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  unfold volumeComponent
  refine Matrix.det_eq_zero_of_row_eq_zero ((I.orderIsoOfFin h).symm ⟨r, hrI⟩) fun y => ?_
  rw [Matrix.submatrix_apply, hrx]
  exact exp_keepsSpan hX θ _ (J.orderEmbOfFin_mem rfl y) r hrJ

/-! ## The first order -/

set_option backward.isDefEq.respectTransparency false in
/-- Each entry of `exp(θX)` has at `θ = 0` the derivative of the same entry of `X`. -/
theorem hasDerivAt_exp_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    HasDerivAt (fun θ : ℝ => NormedSpace.exp ((θ : ℂ) • X) r c) (X r c) 0 := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • X))
      (NormedSpace.exp (((0 : ℝ) : ℂ) • X) * X) ((0 : ℝ) : ℂ) :=
    hasDerivAt_exp_smul_const X ((0 : ℝ) : ℂ)
  open scoped Matrix.Norms.Operator in
  have h2 := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ r c)).hasFDerivAt.comp_hasDerivAt
    ((0 : ℝ) : ℂ) h1
  have h3 := h2.comp_ofReal
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply,
    Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul] at h3
  exact h3

/-- The derivative at `θ = 0` of a component of the oriented volume of `J` under `exp(θX)`, by the
expansion of the minor over the permutations. -/
theorem hasDerivAt_volumeComponent {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (I J : Finset (Fin n))
    (h : I.card = J.card) :
    HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) I J h)
      (∑ σ : Equiv.Perm (Fin J.card), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i, (∏ x ∈ Finset.univ.erase i,
            (1 : Matrix (Fin n) (Fin n) ℂ) (I.orderEmbOfFin h (σ x)) (J.orderEmbOfFin rfl x)) *
          X (I.orderEmbOfFin h (σ i)) (J.orderEmbOfFin rfl i)) 0 := by
  have hfun : (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) I J h) =
      fun θ : ℝ => ∑ σ : Equiv.Perm (Fin J.card), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, NormedSpace.exp ((θ : ℂ) • X) (I.orderEmbOfFin h (σ i)) (J.orderEmbOfFin rfl i) := by
    funext θ
    rw [volumeComponent, Matrix.det_apply']
    rfl
  rw [hfun]
  have h1 : ∀ x y : Fin n, NormedSpace.exp (((0 : ℝ) : ℂ) • X) x y = (1 : Matrix (Fin n) (Fin n) ℂ) x y := by
    intro x y
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.const_mul _ ?_
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i (θ : ℝ) => NormedSpace.exp ((θ : ℂ) • X) (I.orderEmbOfFin h (σ i)) (J.orderEmbOfFin rfl i))
    (f' := fun i => X (I.orderEmbOfFin h (σ i)) (J.orderEmbOfFin rfl i)) (x := (0 : ℝ))
    (fun i _ => hasDerivAt_exp_apply X _ _)
  simp only [h1, smul_eq_mul] at hp
  exact hp

/-- **(2) The first order at the rows `J`**: the component at `J` has at `θ = 0` the derivative
`Tr(X|V_J)`. -/
theorem hasDerivAt_volumeComponent_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n)) :
    HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl)
      (∑ j ∈ J, X j j) 0 := by
  refine (hasDerivAt_volumeComponent X J J rfl).congr_deriv ?_
  rw [← sum_orderEmbOfFin J (fun j => X j j)]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin J.card))]
  · simp [Matrix.one_apply]
  · intro σ _ hσ
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
      by_contra hcon
      push Not at hcon
      exact hσ (Equiv.ext hcon)
    obtain ⟨x, hxi, hx⟩ : ∃ x, x ≠ i ∧ σ x ≠ x := by
      by_cases hyi : y = i
      · subst hyi
        exact ⟨σ y, hy, fun h1 => hy (σ.injective h1)⟩
      · exact ⟨y, hyi, hy⟩
    have hzero : (1 : Matrix (Fin n) (Fin n) ℂ) (J.orderEmbOfFin rfl (σ x)) (J.orderEmbOfFin rfl x) = 0 :=
      Matrix.one_apply_ne fun h1 => hx ((J.orderEmbOfFin rfl).injective h1)
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hxi, Finset.mem_univ x⟩) hzero, zero_mul]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

/-- The lines of `J - {a} + {r}` are as many as those of `J`. -/
theorem card_insert_erase {n : ℕ} {J : Finset (Fin n)} {a r : Fin n} (ha : a ∈ J) (hr : r ∉ J) :
    (insert r (J.erase a)).card = J.card := by
  rw [Finset.card_insert_of_notMem (fun h => hr (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem ha]
  have := Finset.card_pos.2 ⟨a, ha⟩
  omega

/-- The positions of `J` and of a set `I` with as many lines correspond, when the lines of `J` other than
the one at the position `p` lie in `I` and `r ∈ I` is not among them: exactly one permutation `σ` of the
positions puts the line of `J` at `y ≠ p` at the position `σ y` of `I`, and `r` at `σ p`. -/
theorem exists_perm_of_exchange {n : ℕ} {I J : Finset (Fin n)} (h : I.card = J.card) (p : Fin J.card)
    {r : Fin n} (hrI : r ∈ I) (hκI : ∀ y, y ≠ p → J.orderEmbOfFin rfl y ∈ I)
    (hκr : ∀ y, y ≠ p → J.orderEmbOfFin rfl y ≠ r) :
    ∃ σ : Equiv.Perm (Fin J.card),
      (∀ y, y ≠ p → I.orderEmbOfFin h (σ y) = J.orderEmbOfFin rfl y) ∧ I.orderEmbOfFin h (σ p) = r ∧
      ∀ τ : Equiv.Perm (Fin J.card),
        (∀ y, y ≠ p → I.orderEmbOfFin h (τ y) = J.orderEmbOfFin rfl y) → τ = σ := by
  let g : Fin J.card → Fin n := fun y => if y = p then r else J.orderEmbOfFin rfl y
  have hg : ∀ y, g y ∈ I := by
    intro y
    by_cases hy : y = p
    · simp only [g, ite_eq_left hy]
      exact hrI
    · simp only [g, ite_eq_right hy]
      exact hκI y hy
  have hginj : Function.Injective g := by
    intro y z hyz
    by_cases hy : y = p <;> by_cases hz : z = p
    · rw [hy, hz]
    · simp only [g, ite_eq_left hy, ite_eq_right hz] at hyz
      exact absurd hyz.symm (hκr z hz)
    · simp only [g, ite_eq_right hy, ite_eq_left hz] at hyz
      exact absurd hyz (hκr y hy)
    · simp only [g, ite_eq_right hy, ite_eq_right hz] at hyz
      exact (J.orderEmbOfFin rfl).injective hyz
  let f : Fin J.card → Fin J.card := fun y => (I.orderIsoOfFin h).symm ⟨g y, hg y⟩
  have hfinj : Function.Injective f := by
    intro y z hyz
    have h2 := congrArg (fun w => ((I.orderIsoOfFin h) w : Fin n)) hyz
    simp only [f, OrderIso.apply_symm_apply] at h2
    exact hginj h2
  let σ : Equiv.Perm (Fin J.card) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hσ : ∀ y, I.orderEmbOfFin h (σ y) = g y := by
    intro y
    show ((I.orderIsoOfFin h) ((I.orderIsoOfFin h).symm ⟨g y, hg y⟩) : Fin n) = g y
    rw [OrderIso.apply_symm_apply]
  have hoffσ : ∀ y, y ≠ p → I.orderEmbOfFin h (σ y) = J.orderEmbOfFin rfl y := by
    intro y hy
    rw [hσ]
    simp only [g, ite_eq_right hy]
  refine ⟨σ, hoffσ, by rw [hσ]; simp only [g, ite_eq_left rfl], fun τ hτ => ?_⟩
  have hoff : ∀ y, y ≠ p → τ y = σ y := by
    intro y hy
    apply (I.orderEmbOfFin h).injective
    rw [hτ y hy, hoffσ y hy]
  refine Equiv.ext fun y => ?_
  by_cases hy : y = p
  · subst hy
    have hz : τ (τ.symm (σ y)) = σ y := Equiv.apply_symm_apply τ (σ y)
    by_cases hzp : τ.symm (σ y) = y
    · rw [hzp] at hz
      exact hz
    · have h3 := hoff _ hzp
      rw [hz] at h3
      exact absurd (σ.injective h3).symm hzp
  · exact hoff y hy

/-- The component at `J - {a} + {r}` (`a ∈ J`, `r ∉ J`): the permutation `σ₀` of the positions that puts the
lines of `J` other than `a` at their positions in `J - {a} + {r}` keeps their order and moves the position of
`a` in `J` to the position of `r` in `J - {a} + {r}`; for every `X` the derivative at `θ = 0` is
`sgn σ₀ · X_ra`. -/
theorem exists_exchange_deriv {n : ℕ} {J : Finset (Fin n)} {a r : Fin n} (ha : a ∈ J) (hr : r ∉ J) :
    ∃ σ₀ : Equiv.Perm (Fin J.card),
      (∀ y z, y ≠ (J.orderIsoOfFin rfl).symm ⟨a, ha⟩ → z ≠ (J.orderIsoOfFin rfl).symm ⟨a, ha⟩ →
        y < z → σ₀ y < σ₀ z) ∧
      σ₀ ((J.orderIsoOfFin rfl).symm ⟨a, ha⟩) =
        ((insert r (J.erase a)).orderIsoOfFin (card_insert_erase ha hr)).symm
          ⟨r, Finset.mem_insert_self r _⟩ ∧
      ∀ X : Matrix (Fin n) (Fin n) ℂ,
        HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) (insert r (J.erase a)) J
          (card_insert_erase ha hr)) (((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * X r a) 0 := by
  have h : (insert r (J.erase a)).card = J.card := card_insert_erase ha hr
  have hκp : J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm ⟨a, ha⟩) = a := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have haI : a ∉ insert r (J.erase a) := by
    rw [Finset.mem_insert, Finset.mem_erase]
    rintro (h1 | ⟨h1, -⟩)
    · exact hr (h1 ▸ ha)
    · exact h1 rfl
  have hrI : r ∈ insert r (J.erase a) := Finset.mem_insert_self r _
  have hκI : ∀ y, y ≠ (J.orderIsoOfFin rfl).symm ⟨a, ha⟩ →
      J.orderEmbOfFin rfl y ∈ insert r (J.erase a) := by
    intro y hy
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_erase]
    exact ⟨fun h1 => hy ((J.orderEmbOfFin rfl).injective (h1.trans hκp.symm)), J.orderEmbOfFin_mem rfl y⟩
  have hκr : ∀ y, y ≠ (J.orderIsoOfFin rfl).symm ⟨a, ha⟩ → J.orderEmbOfFin rfl y ≠ r :=
    fun y _ h1 => hr (h1 ▸ J.orderEmbOfFin_mem rfl y)
  obtain ⟨σ₀, hσ₀, hσ₀p, huniq⟩ := exists_perm_of_exchange h _ hrI hκI hκr
  refine ⟨σ₀, fun y z hy hz hyz => ?_, ?_, fun X => ?_⟩
  · apply ((insert r (J.erase a)).orderEmbOfFin h).lt_iff_lt.1
    rw [hσ₀ y hy, hσ₀ z hz]
    exact (J.orderEmbOfFin rfl).lt_iff_lt.2 hyz
  · apply ((insert r (J.erase a)).orderIsoOfFin (card_insert_erase ha hr)).injective
    rw [OrderIso.apply_symm_apply]
    apply Subtype.ext
    rw [Finset.coe_orderIsoOfFin_apply]
    exact hσ₀p
  · refine (hasDerivAt_volumeComponent X _ J h).congr_deriv ?_
    have hfar : ∀ σ : Equiv.Perm (Fin J.card), (1 : Matrix (Fin n) (Fin n) ℂ)
        ((insert r (J.erase a)).orderEmbOfFin h (σ ((J.orderIsoOfFin rfl).symm ⟨a, ha⟩)))
        (J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm ⟨a, ha⟩)) = 0 := by
      intro σ
      rw [hκp]
      apply Matrix.one_apply_ne
      intro h1
      have hmem := Finset.orderEmbOfFin_mem (insert r (J.erase a)) h
        (σ ((J.orderIsoOfFin rfl).symm ⟨a, ha⟩))
      rw [h1] at hmem
      exact haI hmem
    rw [Finset.sum_eq_single σ₀]
    · congr 1
      rw [Finset.sum_eq_single ((J.orderIsoOfFin rfl).symm ⟨a, ha⟩)]
      · rw [Finset.prod_eq_one, one_mul, hσ₀p, hκp]
        intro y hy
        rw [hσ₀ y (Finset.ne_of_mem_erase hy), Matrix.one_apply_eq]
      · intro i _ hip
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hip, Finset.mem_univ _⟩) (hfar σ₀),
          zero_mul]
      · intro h1
        exact absurd (Finset.mem_univ _) h1
    · intro σ _ hσ
      apply mul_eq_zero_of_right
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hip : i = (J.orderIsoOfFin rfl).symm ⟨a, ha⟩
      · obtain ⟨y, hyp, hy⟩ : ∃ y, y ≠ (J.orderIsoOfFin rfl).symm ⟨a, ha⟩ ∧
            (insert r (J.erase a)).orderEmbOfFin h (σ y) ≠ J.orderEmbOfFin rfl y := by
          by_contra hcon
          push Not at hcon
          exact hσ (huniq σ hcon)
        have hzero : (1 : Matrix (Fin n) (Fin n) ℂ) ((insert r (J.erase a)).orderEmbOfFin h (σ y))
            (J.orderEmbOfFin rfl y) = 0 := Matrix.one_apply_ne hy
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h1 => hyp (h1.trans hip), Finset.mem_univ y⟩)
          hzero, zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hip, Finset.mem_univ _⟩) (hfar σ),
          zero_mul]
    · intro h1
      exact absurd (Finset.mem_univ _) h1

/-- **(2) The first order at the rows `J - {a} + {r}`**: for `a ∈ J`, `r ∉ J`, the component at
`J - {a} + {r}` has at `θ = 0` the derivative `ε X_ra`, with one sign `ε = ±1` for every `X`. -/
theorem hasDerivAt_volumeComponent_exchange {n : ℕ} {J : Finset (Fin n)} {a r : Fin n} (ha : a ∈ J)
    (hr : r ∉ J) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ,
      HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) (insert r (J.erase a)) J
        (card_insert_erase ha hr)) (ε * X r a) 0 := by
  obtain ⟨σ₀, -, -, hd⟩ := exists_exchange_deriv ha hr
  refine ⟨((Equiv.Perm.sign σ₀ : ℤ) : ℂ), ?_, hd⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | h1
  · left
    rw [h1]
    simp
  · right
    rw [h1]
    simp

/-- A permutation of the positions that moves `p` to `q` and keeps the order of the other positions has the
sign `(-1)^(p + q)`. -/
theorem sign_of_moves {m : ℕ} (σ : Equiv.Perm (Fin m)) (p q : Fin m) (hσp : σ p = q)
    (hmono : ∀ y z, y ≠ p → z ≠ p → y < z → σ y < σ z) :
    Equiv.Perm.sign σ = (-1) ^ ((p : ℕ) + (q : ℕ)) := by
  obtain _ | k := m
  · exact p.elim0
  have hcard : (Finset.univ.erase q).card = k := by simp
  have hsucc : ∀ j : Fin k, σ (p.succAbove j) = q.succAbove j := by
    have h1 : (fun j : Fin k => σ (p.succAbove j)) = (Finset.univ.erase q).orderEmbOfFin hcard := by
      apply Finset.orderEmbOfFin_unique
      · intro j
        rw [Finset.mem_erase]
        refine ⟨fun h => ?_, Finset.mem_univ _⟩
        rw [← hσp] at h
        exact Fin.succAbove_ne p j (σ.injective h)
      · intro i j hij
        exact hmono _ _ (Fin.succAbove_ne p i) (Fin.succAbove_ne p j) ((Fin.strictMono_succAbove p) hij)
    have h2 : (fun j : Fin k => q.succAbove j) = (Finset.univ.erase q).orderEmbOfFin hcard := by
      apply Finset.orderEmbOfFin_unique
      · intro j
        exact Finset.mem_erase.2 ⟨Fin.succAbove_ne q j, Finset.mem_univ _⟩
      · exact Fin.strictMono_succAbove q
    intro j
    exact congrFun (h1.trans h2.symm) j
  have hσeq : σ = (Fin.cycleRange q).symm * Fin.cycleRange p := by
    refine Equiv.ext fun y => ?_
    rw [Equiv.Perm.mul_apply]
    rcases Fin.eq_self_or_eq_succAbove p y with hy | ⟨j, hj⟩
    · rw [hy, hσp, Fin.cycleRange_self, Fin.cycleRange_symm_zero]
    · rw [hj, hsucc, Fin.cycleRange_succAbove, Fin.cycleRange_symm_succ]
  rw [hσeq, Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Fin.sign_cycleRange,
    ← pow_add, add_comm]

/-- **(2) The sign of the position**: for `a ∈ J`, `r ∉ J`, the derivative at `θ = 0` of the component at
`J - {a} + {r}` is `(-1)^(p + q) X_ra`, where `p` is the position of `a` in `J` and `q` that of `r` in
`J - {a} + {r}`, both counted from `0` in increasing order. -/
theorem hasDerivAt_volumeComponent_exchange_sign {n : ℕ} {J : Finset (Fin n)} {a r : Fin n} (ha : a ∈ J)
    (hr : r ∉ J) (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) (insert r (J.erase a)) J
        (card_insert_erase ha hr))
      ((-1) ^ (((J.orderIsoOfFin rfl).symm ⟨a, ha⟩ : ℕ) +
        (((insert r (J.erase a)).orderIsoOfFin (card_insert_erase ha hr)).symm
          ⟨r, Finset.mem_insert_self r _⟩ : ℕ)) * X r a) 0 := by
  obtain ⟨σ₀, hmono, hp, hd⟩ := exists_exchange_deriv ha hr
  have hs := sign_of_moves σ₀ _ _ hp hmono
  convert hd X using 2
  simp [hs]

/-- **Statement 2, the first order**: for every `X` and `J`, the component at `J` of the oriented volume of
`J` under `exp(θX)` has at `θ = 0` the derivative `Tr(X|V_J)`; for `a ∈ J`, `r ∉ J`, the component at
`J - {a} + {r}` has there the derivative `ε X_ra` with `ε = 1` or `ε = -1`: `ε = (-1)^(p + q)`, the sign of
the positions of `a` in `J` and of `r` in `J - {a} + {r}`. -/
theorem first_order {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n)) :
    HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl)
      (∑ j ∈ J, X j j) 0 ∧
    ∀ a (ha : a ∈ J) r (hr : r ∉ J), ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ε = (-1) ^ (((J.orderIsoOfFin rfl).symm ⟨a, ha⟩ : ℕ) +
        (((insert r (J.erase a)).orderIsoOfFin (card_insert_erase ha hr)).symm
          ⟨r, Finset.mem_insert_self r _⟩ : ℕ)) ∧
      HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) (insert r (J.erase a)) J
        (card_insert_erase ha hr)) (ε * X r a) 0 := by
  refine ⟨hasDerivAt_volumeComponent_self X J, fun a ha r hr =>
    ⟨_, neg_one_pow_eq_or ℂ _, rfl, hasDerivAt_volumeComponent_exchange_sign ha hr X⟩⟩

/-! ## The component at `J` -/

/-- A function of `θ` that is multiplicative, one at `0`, with the derivative `c` at `0`, is `exp(θ c)`. -/
theorem eq_exp_of_mul {f : ℝ → ℂ} {c : ℂ} (hmul : ∀ θ s, f (θ + s) = f θ * f s) (h0 : f 0 = 1)
    (hd : HasDerivAt f c 0) (θ : ℝ) : f θ = Complex.exp ((θ : ℂ) * c) := by
  have hderiv : ∀ t, HasDerivAt f (f t * c) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x - t) 1 t := (hasDerivAt_id' t).sub_const t
    have h2 : HasDerivAt f c ((fun x : ℝ => x - t) t) := by simpa using hd
    have h3 := (HasDerivAt.scomp (h := fun x : ℝ => x - t) t h2 h1).const_mul (f t)
    have hfun : (fun x => f t * (f ∘ fun x : ℝ => x - t) x) = f := by
      funext x
      simp only [Function.comp_apply]
      rw [← hmul t (x - t), add_sub_cancel]
    rw [hfun, one_smul] at h3
    exact h3
  let g : ℝ → ℂ := fun x => f x * Complex.exp (-((x : ℂ) * c))
  have hgd : ∀ x, HasDerivAt g 0 x := by
    intro x
    have he : HasDerivAt (fun y : ℝ => -((y : ℂ) * c)) (-(1 * c)) x := by
      have h5 := (((hasDerivAt_id' x).ofReal_comp).mul_const c).fun_neg
      simpa using h5
    have h4 := (hderiv x).fun_mul he.cexp
    convert h4 using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hgd x).differentiableAt) (fun x => (hgd x).deriv)
    θ 0
  have hg0 : g 0 = 1 := by
    simp [g, h0]
  have hgθ : f θ * Complex.exp (-((θ : ℂ) * c)) = 1 := by
    rw [← hg0]
    exact hconst
  calc f θ = f θ * Complex.exp (-((θ : ℂ) * c)) * Complex.exp ((θ : ℂ) * c) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp ((θ : ℂ) * c) := by rw [hgθ, one_mul]

/-- The component at `J` is multiplicative in `θ` when `X` keeps `V_J`. -/
theorem volumeComponent_exp_add {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} {J : Finset (Fin n)}
    (hX : ∀ j ∈ J, ∀ r ∉ J, X r j = 0) (θ s : ℝ) :
    volumeComponent (NormedSpace.exp (((θ + s : ℝ) : ℂ) • X)) J J rfl =
      volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl *
        volumeComponent (NormedSpace.exp ((s : ℂ) • X)) J J rfl := by
  have hc : Commute ((θ : ℂ) • X) ((s : ℂ) • X) := ((Commute.refl X).smul_left _).smul_right _
  rw [Complex.ofReal_add, add_smul, Matrix.exp_add_of_commute _ _ hc]
  unfold volumeComponent
  rw [submatrix_mul_of_keeps _ _ (exp_keepsSpan hX s), Matrix.det_mul]

/-- **(1 iii)** If `X` keeps `V_J`, the component at `J` of the oriented volume of `J` under `exp(θX)` is
`exp(θ Tr(X|V_J))`. -/
theorem volumeComponent_exp_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} {J : Finset (Fin n)}
    (hX : ∀ j ∈ J, ∀ r ∉ J, X r j = 0) (θ : ℝ) :
    volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl =
      Complex.exp ((θ : ℂ) * ∑ j ∈ J, X j j) := by
  refine eq_exp_of_mul (f := fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl)
    (fun θ s => volumeComponent_exp_add hX θ s) ?_ (hasDerivAt_volumeComponent_self X J) θ
  show volumeComponent (NormedSpace.exp (((0 : ℝ) : ℂ) • X)) J J rfl = 1
  rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  unfold volumeComponent
  rw [Matrix.submatrix_one _ (J.orderEmbOfFin rfl).injective, Matrix.det_one]

/-- **Statement 1, the span is kept**: if `X` maps `V_J` into itself, then for every real `θ`, with
`M = exp(θX)`: `M` maps `V_J` into itself; the component at every `I ≠ J` vanishes; the component at `J` is
`exp(θ Tr(X|V_J))`. -/
theorem exp_span_kept {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} {J : Finset (Fin n)}
    (hX : ∀ j ∈ J, ∀ r ∉ J, X r j = 0) (θ : ℝ) :
    (∀ j ∈ J, ∀ r ∉ J, NormedSpace.exp ((θ : ℂ) • X) r j = 0) ∧
    (∀ (I : Finset (Fin n)) (h : I.card = J.card), I ≠ J →
      volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) I J h = 0) ∧
    volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl =
      Complex.exp ((θ : ℂ) * ∑ j ∈ J, X j j) :=
  ⟨exp_keepsSpan hX θ, fun _ h hI => volumeComponent_exp_of_ne hX θ hI h, volumeComponent_exp_self hX θ⟩

/-- On all lines: `det exp(θX) = exp(θ Tr X)`. -/
theorem det_exp_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    (NormedSpace.exp ((θ : ℂ) • X)).det = Complex.exp ((θ : ℂ) * X.trace) := by
  have hX : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ r ∉ (Finset.univ : Finset (Fin n)), X r j = 0 :=
    fun _ _ r hr => absurd (Finset.mem_univ r) hr
  have h1 := volumeComponent_exp_self hX θ
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n :=
    Equiv.ofBijective ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)
      ⟨((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl).injective, fun y => by
        have hy : y ∈ Set.range ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.2 (Finset.mem_univ y)
        exact hy⟩
  unfold volumeComponent at h1
  rw [← Matrix.det_submatrix_equiv_self e]
  exact h1

/-! ## The criterion is the oriented volume -/

/-- **Statement 3, the criterion is the oriented volume**: `X` maps `V_J` into itself with vanishing trace
on `V_J` exactly when `exp(θX)` fixes the oriented volume of `J` for every real `θ`. -/
theorem fixesReading_iff_fixesVolume (X : Matrix (Fin 5) (Fin 5) ℂ) (J : Finset (Fin 5)) :
    FixesReading X J ↔ ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) J := by
  constructor
  · rintro ⟨hX, htr⟩ θ I h
    by_cases hIJ : I = J
    · subst hIJ
      rw [ite_eq_left rfl, volumeComponent_exp_self hX θ, htr, mul_zero, Complex.exp_zero]
    · rw [ite_eq_right hIJ]
      exact volumeComponent_exp_of_ne hX θ hIJ h
  · intro hfix
    refine ⟨fun a ha r hr => ?_, ?_⟩
    · obtain ⟨ε, hε, hd⟩ := hasDerivAt_volumeComponent_exchange ha hr
      have hne : insert r (J.erase a) ≠ J := fun h1 => hr (h1 ▸ Finset.mem_insert_self r _)
      have hc : HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X))
          (insert r (J.erase a)) J (card_insert_erase ha hr)) 0 0 := by
        have hconst : (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X))
            (insert r (J.erase a)) J (card_insert_erase ha hr)) = fun _ => 0 := by
          funext θ
          rw [hfix θ _ (card_insert_erase ha hr), ite_eq_right hne]
        rw [hconst]
        exact hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℂ))
      have h0 := (hd X).unique hc
      rcases hε with rfl | rfl
      · simpa using h0
      · simpa using h0
    · have hc : HasDerivAt (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl) 0 0 := by
        have hconst : (fun θ : ℝ => volumeComponent (NormedSpace.exp ((θ : ℂ) • X)) J J rfl) =
            fun _ => 1 := by
          funext θ
          rw [hfix θ J rfl, ite_eq_left rfl]
        rw [hconst]
        exact hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℂ))
      exact (hasDerivAt_volumeComponent_self X J).unique hc

/-! ## Joined to the library: the four spaces of generators -/

/-- **(4 i)** Every element of `R₃` fixes, for every `θ`, the oriented volume of each set that the turn
distinguishes. -/
theorem fixesVolume_turnSet_R3 (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    ∀ X ∈ R3 h k, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k s) :=
  fun X hX => (fixesReading_iff_fixesVolume X _).1 (fixes_turnSet_R3 h k hk s X hX)

/-- **(4 ii)** Every element of `R₂` fixes it for every `θ` exactly for the set `{h}`. -/
theorem fixesVolume_turnSet_R2_iff (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    (∀ X ∈ R2 h k, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k s)) ↔ s = h := by
  rw [← fixes_turnSet_R2_iff h k hk s]
  exact forall₂_congr fun X _ => (fixesReading_iff_fixesVolume X _).symm

/-- **(4 iii)** For `R₁` the same holds for no `s`. -/
theorem not_fixesVolume_turnSet_R1 (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    ¬ ∀ X ∈ R1 h k, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k s) :=
  fun hall => not_fixes_turnSet_R1 h k hk s fun X hX => (fixesReading_iff_fixesVolume X _).2 (hall X hX)

/-- **(4 iii)** For `R₀` the same holds for no `s`. -/
theorem not_fixesVolume_turnSet_R0 (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    ¬ ∀ X ∈ R0, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k s) :=
  fun hall => not_fixes_turnSet_R0 h k hk s fun X hX => (fixesReading_iff_fixesVolume X _).2 (hall X hX)

/-! ## The transitions left unchanged -/

/-- **(5) The transitions left unchanged, `d = 3`**: a retained transition `q` lies in
`unchangedTurns h 3` exactly when every element of `R₃` fixes, for every `θ`, the oriented volume of the set
that the turn distinguishes of the line of `q`. -/
theorem mem_unchangedTurns_three_volume (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 3 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R3 h k, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k q.2) := by
  rw [mem_unchangedTurns_three h k hk q]
  exact and_congr_right fun _ => forall₂_congr fun X _ => fixesReading_iff_fixesVolume X _

/-- **(5) `d = 2`.** -/
theorem mem_unchangedTurns_two_volume (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 2 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R2 h k, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k q.2) := by
  rw [mem_unchangedTurns_two h k hk q]
  exact and_congr_right fun _ => forall₂_congr fun X _ => fixesReading_iff_fixesVolume X _

/-- **(5) `d = 1`.** -/
theorem mem_unchangedTurns_one_volume (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 1 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R1 h k, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k q.2) := by
  rw [mem_unchangedTurns_one h k hk q]
  exact and_congr_right fun _ => forall₂_congr fun X _ => fixesReading_iff_fixesVolume X _

/-- **(5) `d = 0`.** -/
theorem mem_unchangedTurns_zero_volume (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 0 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R0, ∀ θ : ℝ, FixesVolume (NormedSpace.exp ((θ : ℂ) • X)) (turnSet h k q.2) := by
  rw [mem_unchangedTurns_zero h k hk q]
  exact and_congr_right fun _ => forall₂_congr fun X _ => fixesReading_iff_fixesVolume X _

end

end ClosedDescription.EndpointWeights
