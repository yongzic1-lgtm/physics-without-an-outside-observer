import Mathlib
import Problem.Graph
import ClosedDescription.Ends.CommonPhase
import ClosedDescription.Ends.Markings

/-!
# The markings on the walk and on the pair: the character, the fifteen signs, a step of a joint outcome

A marking of the pair (`Markings`) puts a phase on part of the six directions of the antisymmetric joint
outcomes; on the walk of the eighty arrivals a marking gives a phase to every turn. This file shows:

* **Relabelling the lines.** A permutation `π` of the five lines acts on the sixteen joint outcomes, the
  eighty arrivals and the three hundred and twenty turns. It fixes the agreement outcome (no line), commutes
  with every step, and leaves the walk unchanged: `B (π x) (π y) = B x y` (`B_relabel`). If the phases of the
  turns are carried along, the weighted step is carried along, and so is its root of full size
  (`root_relabel`). No relabelling of the lines moves the agreement direction `e₀`.
* **The character of the walk.** The thing studied is `MarkingPhases`: the phases that the coordinate
  markings `q_x = diag(1, i^{x_0}, …, i^{x_4})` give to the turns; of modulus one; the phases of a product of
  markings are the products of the phases; two participants carrying the same marking supply one phase
  each, so the square of the phase of a step along `t` is the paired factor `(q_xᵀq_x)₀₀ (q_xᵀq_x)_{tt}`;
  relabelling the marking and the walk together keeps every phase; and the weighted step of every marking
  has a root of full size. Its `character` is the common phase `λ/4` of that root. It is `1` on the marking
  that marks nothing, multiplicative, unchanged by every relabelling of the lines, and `χ² = (−1)^{Σ x}`
  (`character_zero`, `character_add`, `character_relabel`, `character_sq`). Hence it is a power of the
  determinant, `χ(q_x) = (det q_x)^k` with `k = 1` or `3` (`character_det_power`,
  `character_eq_det_pow`), also in the form of `Markings.character_is_det_power` on the six directions
  with the phase origin fixed (`character_det_power_six`, `character_perm_six`).
* **Both orientations occur.** Such phases exist: each joint outcome carries the product of the entries of
  the marking on its lines and every step the determinant (`canonicalPhases`, character `det q_x`); the
  phases of the opposite markings give `(det q_x)³` (`orientations`). The walk fixes the character up to
  this orientation.
* **Six directions.** Read relative to the phase origin, a marking that moves `e₀` has the character of
  `q / q₀`; then the generator on `e₀` has the opposite character of a generator on a line
  (`character_all_neg`), so the invariance under all permutations of the six directions fails
  (`extension_not_perm_invariant`): only the permutations that fix `e₀` act.
* **The marginal in the fifteen signs.** `Γ_j = γ_j` and `Γ_{jk} = iγ_jγ_k` (`j < k`) are Hermitian signs
  with `Tr(Γ_αΓ_β) = 4δ_{αβ}`; with `1` they are a basis (`expansion`). The mean of a sign is
  `Pr(+) − Pr(−) = Tr(ρΓ)` (`mean_eq`); a state is `ρ = ¼(1 + Σ m_αΓ_α)` (`marginal_expansion`); on a joint
  vector of the antisymmetric pair `r = ¼(1 + Σ m_α²)` (`overlap_means`), so `Σ m_α² = 1 − |Q|²`
  (`sum_sq_means`). A quarter rotation `(1 − iγ_j)/√2` followed by a sign reading on `k` reads `iγ_jγ_k`
  (`quarter_conj`, `quarter_mean`); the opposite quarter rotation reads `−iγ_jγ_k` (`quarter_conj'`).
* **A step of a joint outcome.** `(γ_t ⊗ 1)|S⟩ = ±|S △ ḡ_t⟩` for every set of lines (`gamma_mul_ketS`).
* **The time orientation of the marked plane.** For `g` keeping the form of the marking `{h, k}` and a nonzero
  null `x`, `gLg⁻¹x` is orthogonal to `x` and timelike (`conj_L_null`); two timelike vectors orthogonal to `x`
  are never orthogonal (`timelike_pair`); so `(Lx, gLg⁻¹x) ≠ 0` on the whole group, and on the connected
  component of the identity it is negative (`time_orientation`). A reflection of one marked coordinate makes it
  positive (`reflection_reverses`).

Thing: the system's own last steps (a marking), on the walk and on the pair.
Unknown: the common phase of the root of full size of a marking; the marginal in the fifteen signs.
Uses: `Markings` (`chi_unique`, `chi_mul`, `chi_sq`, `character_orientation`, `pairSign`,
`prod_pairSign_lines`, `marking_PD`, `liftLines`, `gamma_sq`, `gamma_anticomm`, `marginals_vecA`,
`overlap_vecA`, `gprod`, `ketS`, `formD`, `formMat`, `Lmat`, `form_L`, `form_L_neg`, `null_blocks`);
`CommonPhase.weightedStep`, `common_phase_root`, `weightedStep_one`;
`IsFrame.words`, `IsFrame.trace_eq_zero`, `IsFrame.omega_eq`; `Problem.Graph` (`step`, `B`, `row_sums`);
`RestEnergy.Turn`.
Gives: `B_relabel`, `root_relabel`; `MarkingPhases`, `MarkingPhases.character`,
`MarkingPhases.character_relabel`, `MarkingPhases.character_det_power`; `orientations`; `expansion`,
`marginal_expansion`, `overlap_means`, `quarter_mean`; `gamma_mul_ketS`; `time_orientation`.
-/

noncomputable section

namespace ClosedDescription.MarkingsWalk

open Matrix Finset Problem.Graph ClosedDescription.RestEnergy ClosedDescription.CommonPhase

/-! ## 1. A relabelling of the lines acts on the walk and leaves it unchanged -/

section Relabel

/-- A relabelling `π` of the five lines carries a set of lines to its image. -/
def relabelSet (π : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) : Finset (Fin 5) := S.map π.toEmbedding

theorem mem_relabelSet (π : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (a : Fin 5) :
    a ∈ relabelSet π S ↔ π.symm a ∈ S :=
  Finset.mem_map_equiv

theorem mem_relabelSet_apply (π : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (a : Fin 5) :
    π a ∈ relabelSet π S ↔ a ∈ S := by
  rw [mem_relabelSet, Equiv.symm_apply_apply]

theorem card_relabelSet (π : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    (relabelSet π S).card = S.card :=
  Finset.card_map _

/-- The four lines other than `t` go to the four lines other than `π t`. -/
theorem relabelSet_g (π : Equiv.Perm (Fin 5)) (t : Fin 5) : relabelSet π (g t) = g (π t) := by
  ext a
  rw [mem_relabelSet]
  simp only [g, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Equiv.symm_apply_eq]

theorem relabelSet_symmDiff (π : Equiv.Perm (Fin 5)) (S T : Finset (Fin 5)) :
    relabelSet π (symmDiff S T) = symmDiff (relabelSet π S) (relabelSet π T) := by
  ext a
  simp only [mem_relabelSet, Finset.mem_symmDiff]

theorem relabelSet_inj (π : Equiv.Perm (Fin 5)) {S T : Finset (Fin 5)} :
    relabelSet π S = relabelSet π T ↔ S = T :=
  Finset.map_inj

theorem relabelSet_symm (π : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    relabelSet π.symm (relabelSet π S) = S := by
  ext a
  rw [mem_relabelSet, mem_relabelSet, Equiv.symm_symm, Equiv.symm_apply_apply]

theorem relabelSet_symm' (π : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    relabelSet π (relabelSet π.symm S) = S := by
  have h := relabelSet_symm π.symm S
  rwa [Equiv.symm_symm] at h

/-- The relabelling on the sixteen joint outcomes. -/
def relabelVtx (π : Equiv.Perm (Fin 5)) (S : Vtx) : Vtx :=
  ⟨relabelSet π S.1, by rw [card_relabelSet]; exact S.2⟩

/-- The agreement outcome (no line) is fixed by every relabelling. -/
theorem relabelVtx_empty (π : Equiv.Perm (Fin 5)) : relabelVtx π vEmpty = vEmpty := by
  apply Subtype.ext
  show relabelSet π ∅ = ∅
  simp [relabelSet]

/-- **A relabelling commutes with the step**: the step along `t` becomes the step along `π t`. -/
theorem relabel_step (π : Equiv.Perm (Fin 5)) (S : Vtx) (t : Fin 5) :
    relabelVtx π (step S t) = step (relabelVtx π S) (π t) := by
  apply Subtype.ext
  show relabelSet π (symmDiff S.1 (g t)) = symmDiff (relabelSet π S.1) (g (π t))
  rw [relabelSet_symmDiff, relabelSet_g]

/-- The relabelling on the eighty arrivals. -/
def relabelFlag (π : Equiv.Perm (Fin 5)) (x : Flag) : Flag := (relabelVtx π x.1, π x.2)

theorem relabelFlag_symm (π : Equiv.Perm (Fin 5)) (x : Flag) :
    relabelFlag π.symm (relabelFlag π x) = x := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact relabelSet_symm π x.1.1
  · exact π.symm_apply_apply x.2

theorem relabelFlag_symm' (π : Equiv.Perm (Fin 5)) (x : Flag) :
    relabelFlag π (relabelFlag π.symm x) = x := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact relabelSet_symm' π x.1.1
  · exact π.apply_symm_apply x.2

/-- The relabelling as a permutation of the arrivals. -/
def relabelFlagEquiv (π : Equiv.Perm (Fin 5)) : Flag ≃ Flag where
  toFun := relabelFlag π
  invFun := relabelFlag π.symm
  left_inv := relabelFlag_symm π
  right_inv := relabelFlag_symm' π

/-- The relabelling on the three hundred and twenty turns. -/
def relabelTurn (π : Equiv.Perm (Fin 5)) (τ : Turn) : Turn :=
  ⟨(relabelFlag π τ.1.1, π τ.1.2), π.injective.ne τ.2⟩

theorem relabelTurn_target (π : Equiv.Perm (Fin 5)) (τ : Turn) :
    (relabelTurn π τ).target = relabelFlag π τ.target := by
  show (step (relabelVtx π τ.1.1.1) (π τ.1.2), π τ.1.2) = (relabelVtx π (step τ.1.1.1 τ.1.2), π τ.1.2)
  rw [relabel_step]

theorem relabelTurn_source (π : Equiv.Perm (Fin 5)) (τ : Turn) :
    source (relabelTurn π τ) = relabelFlag π (source τ) :=
  rfl

theorem relabelTurn_symm' (π : Equiv.Perm (Fin 5)) (τ : Turn) :
    relabelTurn π (relabelTurn π.symm τ) = τ := by
  apply Subtype.ext
  show (relabelFlag π (relabelFlag π.symm τ.1.1), π (π.symm τ.1.2)) = τ.1
  rw [relabelFlag_symm', Equiv.apply_symm_apply]

/-- The condition of a step, carried along a relabelling. -/
theorem step_cond_relabel (π : Equiv.Perm (Fin 5)) (x y : Flag) :
    ((relabelFlag π x).2 ≠ (relabelFlag π y).2 ∧
        (relabelFlag π x).1.1 = symmDiff (relabelFlag π y).1.1 (g (relabelFlag π x).2)) ↔
      (x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)) := by
  show (π x.2 ≠ π y.2 ∧ relabelSet π x.1.1 = symmDiff (relabelSet π y.1.1) (g (π x.2))) ↔ _
  rw [← relabelSet_g, ← relabelSet_symmDiff, relabelSet_inj, π.injective.ne_iff]

/-- **The walk is unchanged by a relabelling of the lines**: `B (π x) (π y) = B x y`. -/
theorem B_relabel (π : Equiv.Perm (Fin 5)) (x y : Flag) :
    B (relabelFlag π x) (relabelFlag π y) = B x y := by
  simp only [B, Matrix.of_apply]
  exact if_congr (step_cond_relabel π x y) rfl rfl

/-- With the phases carried along a relabelling (`w' (π τ) = w τ`), the weighted step is carried along. -/
theorem weightedStep_relabel (π : Equiv.Perm (Fin 5)) {w w' : Turn → ℂ}
    (hw : ∀ τ, w' (relabelTurn π τ) = w τ) (x y : Flag) :
    weightedStep w' (relabelFlag π x) (relabelFlag π y) = weightedStep w x y := by
  simp only [weightedStep, Matrix.of_apply]
  by_cases h : x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)
  · rw [dif_pos ((step_cond_relabel π x y).2 h), dif_pos h]
    exact hw ⟨(y, x.2), h.1⟩
  · rw [dif_neg (fun h' => h ((step_cond_relabel π x y).1 h')), dif_neg h]

/-- **A pattern is carried along**: if `r` is a pattern of the phases `w` with the root `λ`, then
`r ∘ π⁻¹` is a pattern of the carried phases with the same root. -/
theorem mulVec_relabel (π : Equiv.Perm (Fin 5)) {w w' : Turn → ℂ}
    (hw : ∀ τ, w' (relabelTurn π τ) = w τ) {lam : ℂ} {r : Flag → ℂ}
    (heig : (weightedStep w).mulVec r = lam • r) :
    (weightedStep w').mulVec (fun x => r (relabelFlag π.symm x)) =
      lam • fun x => r (relabelFlag π.symm x) := by
  funext x
  obtain ⟨x0, rfl⟩ : ∃ x0, relabelFlag π x0 = x := ⟨relabelFlag π.symm x, relabelFlag_symm' π x⟩
  have hsum : ∑ y0, weightedStep w x0 y0 * r y0 =
      ∑ y, weightedStep w' (relabelFlag π x0) y * r (relabelFlag π.symm y) :=
    Fintype.sum_equiv (relabelFlagEquiv π) _ _ fun y0 => by
      show weightedStep w x0 y0 * r y0 =
        weightedStep w' (relabelFlag π x0) (relabelFlag π y0) *
          r (relabelFlag π.symm (relabelFlag π y0))
      rw [weightedStep_relabel π hw, relabelFlag_symm]
  have h := congrFun heig x0
  simp only [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [relabelFlag_symm, ← h]
  exact hsum.symm

/-- **The root of full size does not depend on the names of the lines.** If the phases of modulus one
are carried along a relabelling, every root of modulus four of the carried phases is the root of the
original phases. -/
theorem root_relabel (π : Equiv.Perm (Fin 5)) {w w' : Turn → ℂ} (hw1 : ∀ τ, ‖w τ‖ = 1)
    (hw : ∀ τ, w' (relabelTurn π τ) = w τ) {lam lam' : ℂ} (hl : ‖lam‖ = 4) (hl' : ‖lam'‖ = 4)
    {r r' : Flag → ℂ} (hr : r ≠ 0) (hr' : r' ≠ 0) (he : (weightedStep w).mulVec r = lam • r)
    (he' : (weightedStep w').mulVec r' = lam' • r') : lam' = lam := by
  have hw1' : ∀ τ, ‖w' τ‖ = 1 := fun τ => by
    have h := hw (relabelTurn π.symm τ)
    rw [relabelTurn_symm'] at h
    rw [h]
    exact hw1 _
  have hrT : (fun x => r (relabelFlag π.symm x)) ≠ 0 := by
    intro h0
    apply hr
    funext x
    have h1 := congrFun h0 (relabelFlag π x)
    simpa [relabelFlag_symm] using h1
  exact Markings.chi_unique w' hw1' hl' hl hr' hrT he' (mulVec_relabel π hw he)

end Relabel

/-! ## 2. The phases of the coordinate markings and the character of the walk -/

section Character

/-- `i^a` for `a ∈ ℤ/4`. -/
def unitPow (a : ZMod 4) : ℂ := Complex.I ^ a.val

theorem I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
  norm_num

theorem I_pow_mod (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]

theorem unitPow_add (a b : ZMod 4) : unitPow (a + b) = unitPow a * unitPow b := by
  unfold unitPow
  rw [ZMod.val_add, I_pow_mod, pow_add]

theorem unitPow_zero : unitPow 0 = 1 := by
  rw [unitPow, ZMod.val_zero, pow_zero]

theorem norm_unitPow (a : ZMod 4) : ‖unitPow a‖ = 1 := by
  rw [unitPow, norm_pow, Complex.norm_I, one_pow]

theorem unitPow_ne_zero (a : ZMod 4) : unitPow a ≠ 0 := by
  intro h
  have h1 := norm_unitPow a
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem unitPow_sq (a : ZMod 4) : unitPow a ^ 2 = (-1) ^ a.val := by
  rw [unitPow, ← pow_mul, mul_comm, pow_mul, Complex.I_sq]

theorem unitPow_sub (a b : ZMod 4) : unitPow (a - b) = unitPow a / unitPow b := by
  rw [eq_div_iff (unitPow_ne_zero b), ← unitPow_add, sub_add_cancel]

theorem unitPow_neg (a : ZMod 4) : unitPow (-a) = unitPow a ^ 3 := by
  have h : -a = a + a + a := by revert a; decide
  rw [h, unitPow_add, unitPow_add]
  ring

theorem unitPow_neg_sq (a : ZMod 4) : unitPow (-a) ^ 2 = unitPow a ^ 2 := by
  have h : -a + -a = a + a := by revert a; decide
  rw [sq, sq, ← unitPow_add, ← unitPow_add, h]

theorem unitPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    unitPow (∑ i ∈ s, f i) = ∏ i ∈ s, unitPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, unitPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, unitPow_add, ih]

/-- The coordinate marking with the entries `i^{x_t}` on the five lines and `1` on the agreement
direction: `q_x = diag(1, i^{x_0}, …, i^{x_4})`. -/
def coordMarking (x : Fin 5 → ZMod 4) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal (Fin.cons (1 : ℂ) (fun t : Fin 5 => unitPow (x t)) : Fin 6 → ℂ)

/-- The product of two coordinate markings is the coordinate marking of the sum. -/
theorem coordMarking_add (x y : Fin 5 → ZMod 4) :
    coordMarking (x + y) = coordMarking x * coordMarking y := by
  unfold coordMarking
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨t, rfl⟩
  · simp only [Fin.cons_zero, mul_one]
  · simp only [Fin.cons_succ, Pi.add_apply, unitPow_add]

/-- The marking with the phase `i` on the lines of `D` is the chapter's marking of the coordinates of
`D`. -/
theorem coordMarking_indicator (D : Finset (Fin 5)) :
    coordMarking (fun t => if t ∈ D then 1 else 0) =
      Markings.marking (Problem.Charges.PD (Markings.liftLines D)) Complex.I := by
  rw [Markings.marking_PD]
  unfold coordMarking
  congr 1
  funext a
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨t, rfl⟩
  · rw [Fin.cons_zero, if_neg (Markings.zero_not_mem_liftLines D)]
  · rw [Fin.cons_succ]
    dsimp only
    by_cases ht : t ∈ D
    · rw [if_pos ht, if_pos ((Markings.mem_liftLines D t).2 ht), unitPow,
        show (1 : ZMod 4).val = 1 from rfl, pow_one]
    · rw [if_neg ht, if_neg (fun h => ht ((Markings.mem_liftLines D t).1 h)), unitPow_zero]

/-- `det q_x = i^{Σ x}`. -/
theorem det_coordMarking (x : Fin 5 → ZMod 4) :
    (coordMarking x).det = Complex.I ^ (∑ t, (x t).val) := by
  rw [coordMarking, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
  simp only [Fin.cons_succ, unitPow]
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- The factor of a step along the line `t` when two participants carry the same marking `q`:
`(qᵀ q)₀₀ (qᵀ q)_{tt}`. -/
def pairedFactor (q : Matrix (Fin 6) (Fin 6) ℂ) (t : Fin 5) : ℂ :=
  (qᵀ * q) 0 0 * (qᵀ * q) t.succ t.succ

theorem pairedFactor_coordMarking (x : Fin 5 → ZMod 4) (t : Fin 5) :
    pairedFactor (coordMarking x) t = (-1) ^ (x t).val := by
  rw [← unitPow_sq]
  simp only [pairedFactor, coordMarking, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The lines on which a marking has an odd exponent. -/
def oddLines (x : Fin 5 → ZMod 4) : Finset (Fin 5) := Finset.univ.filter fun t => (x t).val % 2 = 1

theorem mem_oddLines (x : Fin 5 → ZMod 4) (t : Fin 5) : t ∈ oddLines x ↔ (x t).val % 2 = 1 := by
  simp [oddLines]

/-- The paired factor of a coordinate marking is the paired sign of its odd lines. -/
theorem neg_one_pow_val_eq (x : Fin 5 → ZMod 4) (t : Fin 5) :
    (-1 : ℂ) ^ (x t).val = (Markings.pairSign (oddLines x) t : ℂ) := by
  unfold Markings.pairSign
  by_cases hv : (x t).val % 2 = 1
  · rw [if_pos ((mem_oddLines x t).2 hv), (Nat.odd_iff.2 hv).neg_one_pow]
    norm_num
  · rw [if_neg (fun h => hv ((mem_oddLines x t).1 h)), (Nat.even_iff.2 (by omega)).neg_one_pow]
    norm_num

/-- **The phases that the coordinate markings give to the turns of the walk** (the thing studied). To
every marking `x` a phase on every turn: of modulus one; the phases of a product of markings are the
products of the phases; two participants carrying the same marking supply one phase each, so the square
of the phase of a step along `t` is the paired factor of the marking; relabelling the marking and the walk
together keeps every phase; and the weighted step of every marking has a root of full size. -/
structure MarkingPhases where
  /-- the phase of the marking `x` on the turn `τ` -/
  phase : (Fin 5 → ZMod 4) → Turn → ℂ
  norm_phase : ∀ x τ, ‖phase x τ‖ = 1
  phase_add : ∀ x y τ, phase (x + y) τ = phase x τ * phase y τ
  phase_sq : ∀ x τ, phase x τ ^ 2 = pairedFactor (coordMarking x) τ.1.2
  phase_relabel : ∀ (π : Equiv.Perm (Fin 5)) x τ, phase (x ∘ π.symm) (relabelTurn π τ) = phase x τ
  full_root : ∀ x, ∃ lam : ℂ, ∃ r : Flag → ℂ, ‖lam‖ = 4 ∧ r ≠ 0 ∧
    (weightedStep (phase x)).mulVec r = lam • r

namespace MarkingPhases

variable (Φ : MarkingPhases)

/-- **The character of the walk**: the common phase `λ/4` of the root of full size of the weighted step
of a marking. -/
def character (x : Fin 5 → ZMod 4) : ℂ := Classical.choose (Φ.full_root x) / 4

theorem character_spec (x : Fin 5 → ZMod 4) :
    ∃ r : Flag → ℂ, ‖4 * Φ.character x‖ = 4 ∧ r ≠ 0 ∧
      (weightedStep (Φ.phase x)).mulVec r = (4 * Φ.character x) • r := by
  obtain ⟨r, hl, hr, he⟩ := Classical.choose_spec (Φ.full_root x)
  have h4 : 4 * Φ.character x = Classical.choose (Φ.full_root x) := by
    unfold character
    ring
  exact ⟨r, by rw [h4]; exact hl, hr, by rw [h4]; exact he⟩

/-- The character is the common phase of every root of full size. -/
theorem character_eq {x : Fin 5 → ZMod 4} {lam : ℂ} {r : Flag → ℂ} (hl : ‖lam‖ = 4) (hr : r ≠ 0)
    (he : (weightedStep (Φ.phase x)).mulVec r = lam • r) : Φ.character x = lam / 4 := by
  obtain ⟨r0, hl0, hr0, he0⟩ := Φ.character_spec x
  have h := Markings.chi_unique (Φ.phase x) (Φ.norm_phase x) hl0 hl hr0 hr he0 he
  rw [← h]
  ring

theorem norm_character (x : Fin 5 → ZMod 4) : ‖Φ.character x‖ = 1 := by
  obtain ⟨r, hl, -, -⟩ := Φ.character_spec x
  rw [norm_mul] at hl
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at hl
  linarith

/-- The marking that marks nothing gives every turn the phase one. -/
theorem phase_zero : Φ.phase 0 = fun _ => 1 := by
  funext τ
  have h := Φ.phase_add 0 0 τ
  rw [add_zero] at h
  have hne : Φ.phase 0 τ ≠ 0 := by
    intro h0
    have h1 := Φ.norm_phase 0 τ
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have h2 : Φ.phase 0 τ * (Φ.phase 0 τ - 1) = 0 := by
    rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hne
  · exact sub_eq_zero.1 h3

/-- **`χ(0) = 1`**: the marking that marks nothing gives the step itself, whose root of full size is
`4`, with the constant pattern. -/
theorem character_zero : Φ.character 0 = 1 := by
  have he : (weightedStep (Φ.phase 0)).mulVec (fun _ => (1 : ℂ)) = (4 : ℂ) • fun _ => (1 : ℂ) := by
    rw [Φ.phase_zero, weightedStep_one]
    funext x
    simp only [mulVec_apply_sum, Matrix.map_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Nat.cast_sum, row_sums x]
    norm_num
  have hne : (fun _ : Flag => (1 : ℂ)) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrFun h0 ((vEmpty, 0) : Flag))
  rw [Φ.character_eq (by norm_num) hne he]
  norm_num

/-- **The character is multiplicative**: `χ(x + y) = χ(x) χ(y)`. -/
theorem character_add (x y : Fin 5 → ZMod 4) :
    Φ.character (x + y) = Φ.character x * Φ.character y := by
  obtain ⟨r, hl, hr, he⟩ := Φ.character_spec x
  obtain ⟨r', hl', hr', he'⟩ := Φ.character_spec y
  obtain ⟨r'', hl'', hr'', he''⟩ := Φ.character_spec (x + y)
  have hxy : Φ.phase (x + y) = fun τ => Φ.phase x τ * Φ.phase y τ := funext (Φ.phase_add x y)
  rw [hxy] at he''
  have h := (Markings.chi_mul (Φ.phase x) (Φ.phase y) (Φ.norm_phase x) (Φ.norm_phase y) hl hl' hl''
    hr hr' hr'' he he' he'').1
  have e : ∀ c : ℂ, 4 * c / 4 = c := fun c => by ring
  rwa [e, e, e] at h

/-- **The character does not depend on the names of the lines**: `χ(x ∘ π) = χ(x)` for every
permutation `π` of the five lines. -/
theorem character_relabel (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ZMod 4) :
    Φ.character (x ∘ π) = Φ.character x := by
  obtain ⟨r, hl, hr, he⟩ := Φ.character_spec x
  obtain ⟨r', hl', hr', he'⟩ := Φ.character_spec (x ∘ π)
  have hw : ∀ τ, Φ.phase (x ∘ π) (relabelTurn π.symm τ) = Φ.phase x τ := by
    intro τ
    have h := Φ.phase_relabel π.symm x τ
    rwa [Equiv.symm_symm] at h
  have h := root_relabel π.symm (Φ.norm_phase x) hw hl hl' hr hr' he he'
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

/-- **`χ(x)² = (−1)^{Σ x}`**: compared with two participants carrying the same marking, the square and
the five lines in a row fix the square of the common phase. -/
theorem character_sq (x : Fin 5 → ZMod 4) :
    Φ.character x ^ 2 = (-1) ^ (∑ t, (x t).val) := by
  obtain ⟨r, hl, hr, he⟩ := Φ.character_spec x
  have hpair : ∀ τ : Turn, Φ.phase x τ ^ 2 = (Markings.pairSign (oddLines x) τ.1.2 : ℂ) := by
    intro τ
    rw [Φ.phase_sq, pairedFactor_coordMarking, neg_one_pow_val_eq]
  have h := Markings.chi_sq (oddLines x) (Φ.phase x) (Φ.norm_phase x) (4 * Φ.character x) hl r hr he
    hpair
  have hs : (-1 : ℂ) ^ (∑ t, (x t).val) = (-1) ^ (oddLines x).card := by
    rw [← Finset.prod_pow_eq_pow_sum, Fin.prod_univ_five]
    simp only [neg_one_pow_val_eq]
    exact_mod_cast Markings.prod_pairSign_lines (oddLines x)
  rw [hs, ← h]
  ring

end MarkingPhases

/-- **A character of the coordinate markings of the five lines that does not depend on the names of the
lines is a power of the determinant**: `χ(x) = i^{k Σ x}` for one `k < 4`. -/
theorem character_is_det_power_lines (χ : (Fin 5 → ZMod 4) → ℂ) (h0 : χ 0 = 1)
    (hmul : ∀ x y, χ (x + y) = χ x * χ y) (hperm : ∀ (σ : Equiv.Perm (Fin 5)) x, χ (x ∘ σ) = χ x) :
    ∃ k : ℕ, k < 4 ∧ ∀ x, χ x = Complex.I ^ (k * ∑ a, (x a).val) := by
  have hgen : ∀ a : Fin 5, χ (Pi.single a 1) = χ (Pi.single 0 1) := by
    intro a
    have e : (Pi.single a (1 : ZMod 4) : Fin 5 → ZMod 4) = Pi.single 0 1 ∘ (Equiv.swap a 0) := by
      funext b
      simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [e, hperm]
  have hnsmul : ∀ (n : ℕ) (x : Fin 5 → ZMod 4), χ (n • x) = χ x ^ n := by
    intro n x
    induction n with
    | zero => rw [zero_smul, h0, pow_zero]
    | succ n ih => rw [succ_nsmul, hmul, ih, pow_succ]
  have hsum : ∀ (s : Finset (Fin 5)) (f : Fin 5 → Fin 5 → ZMod 4),
      χ (∑ a ∈ s, f a) = ∏ a ∈ s, χ (f a) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hmul, ih]
  have hdecomp : ∀ x : Fin 5 → ZMod 4,
      x = ∑ a, (x a).val • (Pi.single a (1 : ZMod 4) : Fin 5 → ZMod 4) := by
    intro x
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro a _ hab
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hab), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h
  have h4 : (4 • Pi.single 0 1 : Fin 5 → ZMod 4) = 0 := by decide
  have hζ4 : χ (Pi.single 0 1) ^ 4 = 1 := by rw [← hnsmul, h4, h0]
  obtain ⟨k, hk, hkζ⟩ : ∃ k : ℕ, k < 4 ∧ χ (Pi.single 0 1) = Complex.I ^ k := by
    have h : (χ (Pi.single 0 1) - 1) * (χ (Pi.single 0 1) + 1) * (χ (Pi.single 0 1) - Complex.I) *
        (χ (Pi.single 0 1) + Complex.I) = 0 := by
      linear_combination hζ4 + (1 - χ (Pi.single 0 1) ^ 2) * Complex.I_sq
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact ⟨0, by norm_num, by rw [pow_zero]; linear_combination h⟩
        · exact ⟨2, by norm_num, by rw [Complex.I_sq]; linear_combination h⟩
      · exact ⟨1, by norm_num, by rw [pow_one]; linear_combination h⟩
    · exact ⟨3, by norm_num, by rw [pow_succ, Complex.I_sq]; linear_combination h⟩
  have hgen' : ∀ a : Fin 5, χ (Pi.single a 1) = Complex.I ^ k := fun a => (hgen a).trans hkζ
  refine ⟨k, hk, fun x => ?_⟩
  conv_lhs => rw [hdecomp x]
  rw [hsum]
  simp only [hnsmul, hgen', ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

namespace MarkingPhases

variable (Φ : MarkingPhases)

/-- **The character of the walk is a power of the determinant**, with nothing assumed beyond the thing
studied: `χ(q_x) = i^{k Σ x}`, `k = 1` or `3`. -/
theorem character_det_power :
    ∃ k : ℕ, (k = 1 ∨ k = 3) ∧ ∀ x, Φ.character x = Complex.I ^ (k * ∑ t, (x t).val) := by
  obtain ⟨k, hk, hx⟩ := character_is_det_power_lines Φ.character Φ.character_zero Φ.character_add
    Φ.character_relabel
  refine ⟨k, Markings.character_orientation k hk ?_, hx⟩
  have h1 := Φ.character_sq (Pi.single 0 1)
  rw [hx] at h1
  have hs : ∑ t, ((Pi.single 0 1 : Fin 5 → ZMod 4) t).val = 1 := by decide +kernel
  rw [hs, mul_one, pow_one] at h1
  exact h1

/-- **`χ(q_x) = (det q_x)^k`**, `k = 1` or `3`. -/
theorem character_eq_det_pow :
    ∃ k : ℕ, (k = 1 ∨ k = 3) ∧ ∀ x, Φ.character x = (coordMarking x).det ^ k := by
  obtain ⟨k, hk, hx⟩ := Φ.character_det_power
  refine ⟨k, hk, fun x => ?_⟩
  rw [hx, det_coordMarking, ← pow_mul, mul_comm]

/-- On the marking with the phase `i` on the `d` lines of `D`: `χ = (i^d)^k`. -/
theorem character_indicator :
    ∃ k : ℕ, (k = 1 ∨ k = 3) ∧ ∀ D : Finset (Fin 5),
      Φ.character (fun t => if t ∈ D then 1 else 0) = (Complex.I ^ D.card) ^ k := by
  obtain ⟨k, hk, hx⟩ := Φ.character_det_power
  refine ⟨k, hk, fun D => ?_⟩
  have hs : ∀ D : Finset (Fin 5), ∑ t, ((if t ∈ D then 1 else 0 : ZMod 4)).val = D.card := by
    decide +kernel
  rw [hx, hs D, ← pow_mul, mul_comm]

/-- **The statement on the six directions**, in the form of `Markings.character_is_det_power`, on the
markings with their phase origin `e₀`: `χ(x) = i^{k Σ_a x_a}`. -/
theorem character_det_power_six :
    ∃ k : ℕ, (k = 1 ∨ k = 3) ∧ ∀ x : Fin 6 → ZMod 4, x 0 = 0 →
      Φ.character (fun t => x t.succ) = Complex.I ^ (k * ∑ a, (x a).val) := by
  obtain ⟨k, hk, hx⟩ := Φ.character_det_power
  refine ⟨k, hk, fun x h0 => ?_⟩
  rw [hx, Fin.sum_univ_succ (fun a : Fin 6 => (x a).val), h0, ZMod.val_zero, zero_add]

/-- **The relabellings of the walk are the permutations of the six directions that fix `e₀`**; under
each of them the character is unchanged. -/
theorem character_perm_six (σ : Equiv.Perm (Fin 6)) (hσ : σ 0 = 0) (x : Fin 6 → ZMod 4) :
    Φ.character (fun t => (x ∘ σ) t.succ) = Φ.character (fun t => x t.succ) := by
  obtain ⟨⟨p, π⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
  have hp : p = 0 := by
    rw [Equiv.Perm.decomposeFin_symm_apply_zero] at hσ
    exact hσ
  subst hp
  have e : (fun t : Fin 5 => (x ∘ Equiv.Perm.decomposeFin.symm (0, π)) t.succ) =
      (fun t : Fin 5 => x t.succ) ∘ π := by
    funext t
    simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply]
  rw [e, Φ.character_relabel]

/-- **The generator on `e₀`, read relative to the phase origin, has the opposite character**: the
marking `q/q₀` of `q = diag(i, 1, …, 1)` is `diag(1, −i, …, −i)`, and its character is `−χ(e₁)`. -/
theorem character_all_neg : Φ.character (fun _ => -1) = -Φ.character (Pi.single 0 1) := by
  obtain ⟨k, hk, hx⟩ := Φ.character_det_power
  have s1 : ∑ t : Fin 5, (-1 : ZMod 4).val = 15 := by decide +kernel
  have s2 : ∑ t : Fin 5, ((Pi.single 0 1 : Fin 5 → ZMod 4) t).val = 1 := by decide +kernel
  rw [hx, hx, s1, s2]
  have I3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have e15 : Complex.I ^ 15 = -Complex.I := by
    rw [show (15 : ℕ) = 4 * 3 + 3 from rfl, pow_add, pow_mul, I_pow_four, one_pow, one_mul, I3]
  have e45 : Complex.I ^ 45 = Complex.I := by
    rw [show (45 : ℕ) = 4 * 11 + 1 from rfl, pow_add, pow_mul, I_pow_four, one_pow, one_mul, pow_one]
  rcases hk with rfl | rfl
  · rw [show (1 * 15 : ℕ) = 15 from rfl, show (1 * 1 : ℕ) = 1 from rfl, e15, pow_one]
  · rw [show (3 * 15 : ℕ) = 45 from rfl, show (3 * 1 : ℕ) = 3 from rfl, e45, I3, neg_neg]

/-- **On the six directions the invariance holds only for the permutations that fix `e₀`.** The
character extended to the markings that move the phase origin, relative to it, is not unchanged by the
exchange of `e₀` and `e₁`. -/
theorem extension_not_perm_invariant :
    ¬ ∀ (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → ZMod 4),
      Φ.character (fun t => (x ∘ σ) t.succ - (x ∘ σ) 0) = Φ.character (fun t => x t.succ - x 0) := by
  intro h
  have h1 := h (Equiv.swap 0 1) (Pi.single 1 1)
  have e1 : (fun t : Fin 5 => ((Pi.single 1 1 : Fin 6 → ZMod 4) ∘ Equiv.swap 0 1) t.succ -
      ((Pi.single 1 1 : Fin 6 → ZMod 4) ∘ Equiv.swap 0 1) 0) = fun _ => -1 := by decide +kernel
  have e2 : (fun t : Fin 5 => (Pi.single 1 1 : Fin 6 → ZMod 4) t.succ - (Pi.single 1 1 : Fin 6 → ZMod 4) 0) =
      Pi.single 0 1 := by decide +kernel
  have h3 : Φ.character (fun _ => -1) = Φ.character (Pi.single 0 1) := by
    rw [← e1, ← e2]
    exact h1
  rw [Φ.character_all_neg] at h3
  have h2 : Φ.character (Pi.single 0 1) = 0 := by linear_combination -h3 / 2
  have h4 := Φ.norm_character (Pi.single 0 1)
  rw [h2, norm_zero] at h4
  exact zero_ne_one h4

/-- The reversed orientation: the phases of the opposite markings. -/
def reverse : MarkingPhases where
  phase := fun x => Φ.phase (-x)
  norm_phase := fun x τ => Φ.norm_phase (-x) τ
  phase_add := fun x y τ => by
    show Φ.phase (-(x + y)) τ = Φ.phase (-x) τ * Φ.phase (-y) τ
    rw [neg_add]
    exact Φ.phase_add (-x) (-y) τ
  phase_sq := fun x τ => by
    show Φ.phase (-x) τ ^ 2 = pairedFactor (coordMarking x) τ.1.2
    rw [Φ.phase_sq, pairedFactor_coordMarking, pairedFactor_coordMarking, ← unitPow_sq, ← unitPow_sq]
    exact unitPow_neg_sq (x τ.1.2)
  phase_relabel := fun π x τ => Φ.phase_relabel π (-x) τ
  full_root := fun x => Φ.full_root (-x)

theorem reverse_character (x : Fin 5 → ZMod 4) : Φ.reverse.character x = Φ.character (-x) := by
  obtain ⟨r, hl, hr, he⟩ := Φ.reverse.character_spec x
  rw [Φ.character_eq (x := -x) hl hr he]
  ring

end MarkingPhases

/-! ### Such phases exist: each joint outcome carries the product of the entries on its lines -/

/-- `Σ_{s ∈ S} x_s`, written over all lines. -/
def outcomeExp (x : Fin 5 → ZMod 4) (S : Finset (Fin 5)) : ZMod 4 :=
  ∑ s, (if s ∈ S then 1 else 0) * x s

/-- The exponent of the phase of a turn: the determinant, times the change of the product over the joint
outcome. -/
def canonicalExp (x : Fin 5 → ZMod 4) (τ : Turn) : ZMod 4 :=
  ∑ s, (1 + (if s ∈ symmDiff τ.1.1.1.1 (g τ.1.2) then 1 else 0) - (if s ∈ τ.1.1.1.1 then 1 else 0)) * x s

/-- The phase of a turn: `i^{Σ x} · i^{Σ_{target} x} / i^{Σ_{source} x}`. -/
def canonicalPhase (x : Fin 5 → ZMod 4) (τ : Turn) : ℂ := unitPow (canonicalExp x τ)

theorem canonicalExp_eq (x : Fin 5 → ZMod 4) (τ : Turn) :
    canonicalExp x τ = ∑ s, x s + outcomeExp x (symmDiff τ.1.1.1.1 (g τ.1.2)) - outcomeExp x τ.1.1.1.1 := by
  unfold canonicalExp outcomeExp
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem canonicalExp_add (x y : Fin 5 → ZMod 4) (τ : Turn) :
    canonicalExp (x + y) τ = canonicalExp x τ + canonicalExp y τ := by
  unfold canonicalExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.add_apply]
  ring

theorem coef_double : ∀ (S : Finset (Fin 5)) (t s : Fin 5),
    (2 + 2 * (if s ∈ symmDiff S (g t) then 1 else 0) - 2 * (if s ∈ S then 1 else 0) -
      2 * (if s = t then 1 else 0) : ZMod 4) = 0 := by
  decide +kernel

/-- Twice the exponent is twice the exponent on the line of the step. -/
theorem canonicalExp_double (x : Fin 5 → ZMod 4) (τ : Turn) :
    canonicalExp x τ + canonicalExp x τ = x τ.1.2 + x τ.1.2 := by
  have h1 : x τ.1.2 + x τ.1.2 = ∑ s, 2 * (if s = τ.1.2 then 1 else 0) * x s := by
    rw [Finset.sum_eq_single τ.1.2 (fun s _ hs => by rw [if_neg hs, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one, two_mul]
  rw [h1, canonicalExp, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro s _
  have h := coef_double τ.1.1.1.1 τ.1.2 s
  linear_combination (x s) * h

theorem canonicalExp_relabel (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ZMod 4) (τ : Turn) :
    canonicalExp (x ∘ π.symm) (relabelTurn π τ) = canonicalExp x τ := by
  unfold canonicalExp
  refine (Fintype.sum_equiv π _ _ fun s => ?_).symm
  show _ = (1 + (if π s ∈ symmDiff (relabelSet π τ.1.1.1.1) (g (π τ.1.2)) then 1 else 0) -
      (if π s ∈ relabelSet π τ.1.1.1.1 then 1 else 0)) * x (π.symm (π s))
  rw [← relabelSet_g, ← relabelSet_symmDiff]
  simp only [mem_relabelSet_apply, Equiv.symm_apply_apply]

theorem canonicalPhase_eq (x : Fin 5 → ZMod 4) :
    canonicalPhase x = fun τ => unitPow (∑ s, x s) * (fun y : Flag => unitPow (outcomeExp x y.1.1)) τ.target /
      (fun y : Flag => unitPow (outcomeExp x y.1.1)) (source τ) := by
  funext τ
  show unitPow (canonicalExp x τ) = unitPow (∑ s, x s) *
    unitPow (outcomeExp x (symmDiff τ.1.1.1.1 (g τ.1.2))) / unitPow (outcomeExp x τ.1.1.1.1)
  rw [canonicalExp_eq, unitPow_sub, unitPow_add]

theorem canonical_root (x : Fin 5 → ZMod 4) :
    (weightedStep (canonicalPhase x)).mulVec (fun y => unitPow (outcomeExp x y.1.1)) =
      (4 * unitPow (∑ s, x s)) • fun y => unitPow (outcomeExp x y.1.1) := by
  rw [canonicalPhase_eq]
  exact common_phase_root (unitPow (∑ s, x s)) (fun y : Flag => unitPow (outcomeExp x y.1.1))
    (fun y => unitPow_ne_zero _)

theorem canonical_pattern_ne_zero (x : Fin 5 → ZMod 4) :
    (fun y : Flag => unitPow (outcomeExp x y.1.1)) ≠ 0 := fun h =>
  unitPow_ne_zero _ (congrFun h ((vEmpty, 0) : Flag))

theorem norm_four_unitPow (a : ZMod 4) : ‖4 * unitPow a‖ = 4 := by
  rw [norm_mul, norm_unitPow, mul_one]
  norm_num

/-- **Such phases exist.** Each joint outcome carries the product `i^{Σ_{s ∈ S} x_s}` of the entries of
the marking on its lines, and every step the determinant `i^{Σ x}`. -/
def canonicalPhases : MarkingPhases where
  phase := canonicalPhase
  norm_phase := fun x τ => norm_unitPow _
  phase_add := fun x y τ => by
    unfold canonicalPhase
    rw [canonicalExp_add, unitPow_add]
  phase_sq := fun x τ => by
    rw [pairedFactor_coordMarking, ← unitPow_sq, canonicalPhase, sq, sq, ← unitPow_add, ← unitPow_add,
      canonicalExp_double]
  phase_relabel := fun π x τ => by
    unfold canonicalPhase
    rw [canonicalExp_relabel]
  full_root := fun x => ⟨4 * unitPow (∑ s, x s), fun y => unitPow (outcomeExp x y.1.1),
    norm_four_unitPow _, canonical_pattern_ne_zero x, canonical_root x⟩

theorem canonical_character (x : Fin 5 → ZMod 4) :
    canonicalPhases.character x = Complex.I ^ (∑ t, (x t).val) := by
  rw [canonicalPhases.character_eq (x := x) (norm_four_unitPow _) (canonical_pattern_ne_zero x)
    (canonical_root x), mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0), unitPow_sum]
  unfold unitPow
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- **Both orientations occur**: the walk fixes the character up to the orientation, `χ = det` and
`χ = det³` both arise from phases of the coordinate markings. -/
theorem orientations :
    (∃ Φ : MarkingPhases, ∀ x, Φ.character x = Complex.I ^ (1 * ∑ t, (x t).val)) ∧
      (∃ Φ : MarkingPhases, ∀ x, Φ.character x = Complex.I ^ (3 * ∑ t, (x t).val)) := by
  refine ⟨⟨canonicalPhases, fun x => by rw [canonical_character, one_mul]⟩,
    ⟨canonicalPhases.reverse, fun x => ?_⟩⟩
  rw [MarkingPhases.reverse_character, canonical_character, ← Finset.prod_pow_eq_pow_sum, mul_comm,
    pow_mul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun t _ => unitPow_neg (x t)

end Character

/-! ## 3. The marginal in the fifteen signs -/

section Signs

open Problem.Words

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The fifteen signs are indexed by the five lines and the ten pairs of lines. -/
abbrev SignIdx : Type := Fin 5 ⊕ {p : Fin 5 × Fin 5 // p.1 < p.2}

theorem card_signIdx : Fintype.card SignIdx = 15 := by decide +kernel

/-- **The fifteen signs**: `Γ_j = γ_j` on a line, `Γ_{jk} = i γ_j γ_k` on a pair of lines `j < k`. -/
def sign (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : SignIdx → Matrix (Fin 4) (Fin 4) ℂ
  | Sum.inl j => γ j
  | Sum.inr p => Complex.I • (γ p.1.1 * γ p.1.2)

/-- The signed word of a sign. -/
def signWord : SignIdx → U 5
  | Sum.inl j => gU j
  | Sum.inr p => gU p.1.1 * gU p.1.2

/-- The scalar of a sign. -/
def signCoef : SignIdx → ℂ
  | Sum.inl _ => 1
  | Sum.inr _ => Complex.I

theorem sign_eq_words (h : IsFrame J γ) (α : SignIdx) :
    sign γ α = signCoef α • h.words (signWord α) := by
  rcases α with j | p
  · simp only [sign, signCoef, signWord, one_smul, h.words_g]
  · simp only [sign, signCoef, signWord, map_mul, h.words_g]

/-- For two different signs the product of their words is none of the four central words. -/
theorem signWord_noncentral : ∀ α β : SignIdx, α ≠ β →
    ¬(signWord α * signWord β = 1 ∨ signWord α * signWord β = nU 0) ∧
      ¬(signWord α * signWord β = zU ∨ signWord α * signWord β = zU * nU 0) := by
  decide +kernel

/-- Each sign squares to one. -/
theorem sign_sq (h : IsFrame J γ) (α : SignIdx) : sign γ α * sign γ α = 1 := by
  rcases α with j | ⟨⟨a, b⟩, hab⟩
  · exact Markings.gamma_sq h j
  · show (Complex.I • (γ a * γ b)) * (Complex.I • (γ a * γ b)) = 1
    have hba : γ b * γ a = -(γ a * γ b) := Markings.gamma_anticomm h (ne_of_gt hab)
    have key : γ a * γ b * (γ a * γ b) = -1 := by
      calc γ a * γ b * (γ a * γ b) = γ a * (γ b * γ a) * γ b := by simp only [Matrix.mul_assoc]
        _ = γ a * (-(γ a * γ b)) * γ b := by rw [hba]
        _ = -((γ a * γ a) * (γ b * γ b)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -1 := by rw [Markings.gamma_sq h a, Markings.gamma_sq h b, Matrix.mul_one]
    rw [smul_mul_smul_comm, Complex.I_mul_I, key, neg_one_smul, neg_neg]

/-- Each sign is Hermitian. -/
theorem sign_herm (h : IsFrame J γ) (α : SignIdx) : (sign γ α)ᴴ = sign γ α := by
  rcases α with j | ⟨⟨a, b⟩, hab⟩
  · exact (h.shared j).1
  · show (Complex.I • (γ a * γ b))ᴴ = Complex.I • (γ a * γ b)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (h.shared a).1, (h.shared b).1,
      Markings.gamma_anticomm h (ne_of_gt hab), Complex.star_def, Complex.conj_I, smul_neg, neg_smul,
      neg_neg]

/-- Each sign has trace zero. -/
theorem trace_sign (h : IsFrame J γ) (α : SignIdx) : (sign γ α).trace = 0 := by
  rcases α with j | ⟨⟨a, b⟩, hab⟩
  · exact (h.shared j).2.1
  · show (Complex.I • (γ a * γ b)).trace = 0
    have h1 : (γ a * γ b).trace = (γ b * γ a).trace := Matrix.trace_mul_comm _ _
    rw [Markings.gamma_anticomm h (ne_of_gt hab), Matrix.trace_neg] at h1
    rw [Matrix.trace_smul, show (γ a * γ b).trace = 0 by linear_combination h1 / 2, smul_zero]

/-- **Trace orthogonality**: `Tr(Γ_α Γ_β) = 4 δ_{αβ}`. -/
theorem trace_sign_mul (h : IsFrame J γ) (α β : SignIdx) :
    (sign γ α * sign γ β).trace = if α = β then 4 else 0 := by
  split_ifs with hab
  · subst hab
    rw [sign_sq h, Matrix.trace_one, Fintype.card_fin]
    norm_num
  · rw [sign_eq_words h, sign_eq_words h, smul_mul_smul_comm, ← map_mul, Matrix.trace_smul,
      h.trace_eq_zero (e := 0) _ (signWord_noncentral α β hab).1 (signWord_noncentral α β hab).2,
      smul_zero]

/-- The sixteen matrices `1, Γ_α`. -/
def basis16 (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : Option SignIdx → Matrix (Fin 4) (Fin 4) ℂ
  | none => 1
  | some α => sign γ α

theorem trace_basis16_mul (h : IsFrame J γ) (u v : Option SignIdx) :
    (basis16 γ u * basis16 γ v).trace = if u = v then 4 else 0 := by
  rcases u with _ | α <;> rcases v with _ | β
  · simp [basis16, Matrix.trace_one]
  · simp [basis16, trace_sign h]
  · simp [basis16, trace_sign h]
  · simp only [basis16, trace_sign_mul h, Option.some.injEq]

theorem linearIndependent_basis16 (h : IsFrame J γ) : LinearIndependent ℂ (basis16 γ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc w
  have h1 := congrArg (fun M => (M * basis16 γ w).trace) hc
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_basis16_mul h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, zero_mul, Matrix.trace_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact h2
  · norm_num at h2

/-- **Every matrix in the sixteen**: `X = ¼ Tr X + Σ_α ¼ Tr(X Γ_α) Γ_α`. -/
theorem expansion (h : IsFrame J γ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    X = (X.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ∑ α, ((X * sign γ α).trace / 4) • sign γ α := by
  have hli := linearIndependent_basis16 h
  have hcard : Fintype.card (Option SignIdx) = Module.finrank ℂ (Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Module.finrank_matrix, Fintype.card_option, card_signIdx]
    simp
  have hspan := hli.span_eq_top_of_card_eq_finrank hcard
  have hX : X ∈ Submodule.span ℂ (Set.range (basis16 γ)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
  have hcoef : ∀ w, (X * basis16 γ w).trace = 4 * c w := by
    intro w
    rw [← hc]
    simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_basis16_mul h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  have hX2 : X = ∑ u, ((X * basis16 γ u).trace / 4) • basis16 γ u := by
    conv_lhs => rw [← hc]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hcoef u]
    congr 1
    ring
  rw [Fintype.sum_option] at hX2
  simp only [basis16, Matrix.mul_one] at hX2
  exact hX2

/-- The two answers of a sign `Γ` (`Γ² = 1`): the projectors `(1 ± Γ)/2`; they add up to one. -/
theorem answers (Γ : Matrix (Fin 4) (Fin 4) ℂ) (hΓ : Γ * Γ = 1) :
    ((1 / 2 : ℂ) • (1 + Γ)) * ((1 / 2 : ℂ) • (1 + Γ)) = (1 / 2 : ℂ) • (1 + Γ) ∧
      ((1 / 2 : ℂ) • (1 - Γ)) * ((1 / 2 : ℂ) • (1 - Γ)) = (1 / 2 : ℂ) • (1 - Γ) ∧
      (1 / 2 : ℂ) • (1 + Γ) + (1 / 2 : ℂ) • (1 - Γ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hΓ]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  · rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, hΓ]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  · module

/-- **The mean of a sign is `Pr(+) − Pr(−) = Tr(ρ Γ)`**, with the probabilities `Tr(ρ (1 ± Γ)/2)`. -/
theorem mean_eq (ρ Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    (ρ * ((1 / 2 : ℂ) • (1 + Γ))).trace - (ρ * ((1 / 2 : ℂ) • (1 - Γ))).trace = (ρ * Γ).trace := by
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_sub, smul_eq_mul]
  ring

/-- The means of a Hermitian matrix are real. -/
theorem mean_real (h : IsFrame J γ) {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρᴴ = ρ) (α : SignIdx) :
    star (ρ * sign γ α).trace = (ρ * sign γ α).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, sign_herm h, hρ,
    Matrix.trace_mul_comm (sign γ α)]

/-- **The marginal in the fifteen signs**: a state `ρ` (`Tr ρ = 1`) is `ρ = ¼ (1 + Σ_α m_α Γ_α)`, with
the means `m_α = Tr(ρ Γ_α)`. -/
theorem marginal_expansion (h : IsFrame J γ) (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hρ : ρ.trace = 1) :
    ρ = (1 / 4 : ℂ) • (1 + ∑ α, (ρ * sign γ α).trace • sign γ α) := by
  conv_lhs => rw [expansion h ρ]
  rw [hρ, smul_add, Finset.smul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- **Two matrices read in the fifteen signs**: `Tr(XY) = ¼ (Tr X Tr Y + Σ_α Tr(XΓ_α) Tr(YΓ_α))`. -/
theorem trace_mul_means (h : IsFrame J γ) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    (X * Y).trace =
      (1 / 4 : ℂ) * (X.trace * Y.trace + ∑ α, (X * sign γ α).trace * (Y * sign γ α).trace) := by
  have e : X * Y = (Y.trace / 4) • X + ∑ α, ((Y * sign γ α).trace / 4) • (X * sign γ α) := by
    conv_lhs => rw [expansion h Y]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Finset.mul_sum]
    simp only [Matrix.mul_smul]
  rw [e, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, mul_add, Finset.mul_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun α _ => by ring

/-- **The overlap read in the fifteen signs**: on a joint vector of the antisymmetric pair with `|ξ| = 1`,
`r = Tr(ρ₁ ρ₂) = ¼ (1 + Σ_α m_α²)`, `m_α = Tr(ρ₁ Γ_α)`. -/
theorem overlap_means (hJ : IsPairing J) (h : IsFrame J γ) (ξ : Fin 6 → ℂ)
    (hξ : Markings.sqNorm ξ = 1) :
    Markings.overlap (Markings.vecA J γ ξ) =
      (1 / 4 : ℂ) * (1 + ∑ α, (Markings.marg₁ (Markings.vecA J γ ξ) * sign γ α).trace ^ 2) := by
  obtain ⟨h21, T, hT, htr, -⟩ := Markings.marginals_vecA hJ h ξ hξ
  have hρ : (Markings.marg₁ (Markings.vecA J γ ξ)).trace = 1 := by
    rw [hT, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htr, Fintype.card_fin, smul_eq_mul]
    norm_num
  unfold Markings.overlap
  rw [h21, trace_mul_means h, hρ]
  simp only [sq]
  ring

/-- With `r = ½ − ¼ |Q|²`: **`Σ_α m_α² = 1 − |Q(ξ)|²`** on a joint vector of the antisymmetric pair. -/
theorem sum_sq_means (hJ : IsPairing J) (h : IsFrame J γ) (ξ : Fin 6 → ℂ)
    (hξ : Markings.sqNorm ξ = 1) :
    ∑ α, (Markings.marg₁ (Markings.vecA J γ ξ) * sign γ α).trace ^ 2 =
      1 - (Complex.normSq (Markings.quad ξ) : ℂ) := by
  have h1 := overlap_means hJ h ξ hξ
  rw [Markings.overlap_vecA hJ h, hξ] at h1
  push_cast at h1
  linear_combination -4 * h1

/-! ### A quarter rotation followed by a sign reading -/

theorem quarter_commute (h : IsFrame J γ) {j k : Fin 5} (hjk : j ≠ k) :
    (1 + Complex.I • γ j) * γ k = γ k * (1 - Complex.I • γ j) := by
  have hkj : γ k * γ j = -(γ j * γ k) := Markings.gamma_anticomm h (Ne.symm hjk)
  rw [add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm, hkj, smul_neg, sub_neg_eq_add]

theorem quarter_commute' (h : IsFrame J γ) {j k : Fin 5} (hjk : j ≠ k) :
    (1 - Complex.I • γ j) * γ k = γ k * (1 + Complex.I • γ j) := by
  have hkj : γ k * γ j = -(γ j * γ k) := Markings.gamma_anticomm h (Ne.symm hjk)
  rw [sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mul_smul_comm, hkj, smul_neg,
    ← sub_eq_add_neg]

/-- `(1 − iγ_j)(1 + iγ_j) = 2`: the quarter rotation `R_j = (1 − iγ_j)/√2` is unitary. -/
theorem quarter_unitary (h : IsFrame J γ) (j : Fin 5) :
    (1 - Complex.I • γ j) * (1 + Complex.I • γ j) = (2 : ℂ) • 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, Markings.gamma_sq h j, Complex.I_mul_I]
  module

/-- `(1 − iγ_j)² = −2iγ_j`: two quarter rotations make the half rotation `−iγ_j`. -/
theorem quarter_sq (h : IsFrame J γ) (j : Fin 5) :
    (1 - Complex.I • γ j) * (1 - Complex.I • γ j) = -(2 * Complex.I) • γ j := by
  rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, Markings.gamma_sq h j, Complex.I_mul_I]
  module

theorem quarter_sq' (h : IsFrame J γ) (j : Fin 5) :
    (1 + Complex.I • γ j) * (1 + Complex.I • γ j) = (2 * Complex.I) • γ j := by
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, Markings.gamma_sq h j, Complex.I_mul_I]
  module

/-- **The quarter rotation about `j` turns the sign on `k` into `iγ_jγ_k`**: `R_j† γ_k R_j = iγ_jγ_k`
for `R_j = (1 − iγ_j)/√2`, written without the factors `1/√2`. -/
theorem quarter_conj (h : IsFrame J γ) {j k : Fin 5} (hjk : j ≠ k) :
    (1 + Complex.I • γ j) * γ k * (1 - Complex.I • γ j) = (2 : ℂ) • (Complex.I • (γ j * γ k)) := by
  have hkj : γ k * γ j = -(γ j * γ k) := Markings.gamma_anticomm h (Ne.symm hjk)
  rw [quarter_commute h hjk, Matrix.mul_assoc, quarter_sq h j, mul_smul_comm, hkj]
  module

/-- With the opposite quarter rotation `(1 + iγ_j)/√2` the same reading gives `−iγ_jγ_k`. -/
theorem quarter_conj' (h : IsFrame J γ) {j k : Fin 5} (hjk : j ≠ k) :
    (1 - Complex.I • γ j) * γ k * (1 + Complex.I • γ j) = -((2 : ℂ) • (Complex.I • (γ j * γ k))) := by
  have hkj : γ k * γ j = -(γ j * γ k) := Markings.gamma_anticomm h (Ne.symm hjk)
  rw [quarter_commute' h hjk, Matrix.mul_assoc, quarter_sq' h j, mul_smul_comm, hkj]
  module

/-- **A quarter rotation about `j` followed by a sign reading on `k` measures `iγ_jγ_k`**: in the rotated
state `R_j ρ R_j†` the mean of `γ_k` is `Tr(ρ · iγ_jγ_k)`. -/
theorem quarter_mean (h : IsFrame J γ) {j k : Fin 5} (hjk : j ≠ k) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    (((1 / 2 : ℂ) • ((1 - Complex.I • γ j) * ρ * (1 + Complex.I • γ j))) * γ k).trace =
      (ρ * (Complex.I • (γ j * γ k))).trace := by
  rw [Matrix.smul_mul, Matrix.trace_smul,
    show (1 - Complex.I • γ j) * ρ * (1 + Complex.I • γ j) * γ k =
      (1 - Complex.I • γ j) * (ρ * ((1 + Complex.I • γ j) * γ k)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm (1 - Complex.I • γ j), Matrix.mul_assoc, quarter_conj h hjk, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

end Signs

/-! ## 4. The joint outcomes of the pair: a step along a line -/

section Outcomes

open Problem.Words

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The signed word of a set of lines: no sign, the lines of the set. -/
def setWord (S : Finset (Fin 5)) : U 5 := ⟨0, fun i => if i ∈ S then 1 else 0⟩

/-- A sorted set of lines is the list of all lines, filtered. -/
theorem sort_eq_filter (S : Finset (Fin 5)) :
    S.sort (· ≤ ·) = (List.finRange 5).filter (fun i => decide (i ∈ S)) := by
  apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort S)
  · rw [List.sortedLT_iff_pairwise]
    exact (List.pairwise_lt_finRange 5).filter _
  · intro a
    simp [Finset.mem_sort, List.mem_filter, List.mem_finRange]

/-- The lines of a set in their order make the word of the set: an ordered product has no sign. -/
theorem setWord_filter : ∀ S : Finset (Fin 5),
    Problem.Words.P gU ((List.finRange 5).filter (fun i => decide (i ∈ S))) = setWord S := by
  decide +kernel

/-- The ordered product `γ_S` is the matrix of the word of `S`. -/
theorem gprod_sort (h : IsFrame J γ) (S : Finset (Fin 5)) :
    Markings.gprod γ (S.sort (· ≤ ·)) = h.words (setWord S) := by
  have hw : ∀ l : List (Fin 5), Markings.gprod γ l = h.words (Problem.Words.P gU l) := by
    intro l
    unfold Markings.gprod Problem.Words.P
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun s _ => (h.words_g s).symm
  rw [hw, sort_eq_filter, setWord_filter]

/-- In the signed words, a step along `t` from `S` is the word of `S △ ḡ_t` times the product of the five,
up to the sign. -/
theorem step_word : ∀ (t : Fin 5) (S : Finset (Fin 5)), ∃ e : ZMod 2,
    gU t * setWord S = zp zU e * (setWord (symmDiff S (g t)) * omega gU) := by
  decide +kernel

/-- **A step along a line moves the joint outcome**: `(γ_t ⊗ 1)|S⟩ = ±|S △ ḡ_t⟩` for every set `S` of lines,
`ḡ_t` the four lines other than `t`. -/
theorem gamma_mul_ketS (hJ : IsPairing J) (h : IsFrame J γ) (t : Fin 5) (S : Finset (Fin 5)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      γ t * Markings.ketS J γ S = ε • Markings.ketS J γ (symmDiff S (g t)) := by
  obtain ⟨e, he⟩ := step_word t S
  have hmat : γ t * h.words (setWord S) =
      zp (-1) e * (h.words (setWord (symmDiff S (g t))) * omega γ) := by
    rw [← h.words_g t, ← map_mul, he, map_mul, map_mul, h.words_zp, h.words_omega]
  unfold Markings.ketS
  rw [← Matrix.mul_assoc, gprod_sort h, gprod_sort h, hmat]
  rcases zmod2_cases e with rfl | rfl <;> rcases h.omega_eq hJ with hω | hω
  · exact ⟨1, Or.inl rfl, by simp only [zp_zero, hω, one_mul, mul_one, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by simp only [zp_zero, hω, one_mul, mul_one, mul_neg, neg_mul, neg_one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by simp only [zp_one, hω, one_mul, mul_one, neg_mul, neg_one_smul]⟩
  · exact ⟨1, Or.inl rfl, by
      simp only [zp_one, hω, one_mul, mul_one, mul_neg, neg_mul, neg_neg, one_smul]⟩

end Outcomes

/-! ## 5. The time orientation of the marked plane: what is finite -/

section Time

open Markings (formD formMat Lmat plusSq minusSq)

theorem formD_neg_right (D : Finset (Fin 6)) (a b : Fin 6 → ℝ) : formD D a (-b) = -formD D a b := by
  unfold formD
  rw [Matrix.mulVec_neg, dotProduct_neg]

theorem formMat_mul_self (D : Finset (Fin 6)) : formMat D * formMat D = 1 := by
  unfold formMat
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  split_ifs <;> norm_num

/-- The group of the marked form: `gᵀ G_D g = G_D`. -/
def orthD (D : Finset (Fin 6)) : Set (Matrix (Fin 6) (Fin 6) ℝ) := {g | gᵀ * formMat D * g = formMat D}

/-- `g⁻¹ = G_D gᵀ G_D` on the group. -/
def ginv (D : Finset (Fin 6)) (g : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  formMat D * gᵀ * formMat D

theorem one_mem_orthD (D : Finset (Fin 6)) : (1 : Matrix (Fin 6) (Fin 6) ℝ) ∈ orthD D := by
  show (1 : Matrix (Fin 6) (Fin 6) ℝ)ᵀ * formMat D * 1 = formMat D
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem ginv_mul {D : Finset (Fin 6)} {g : Matrix (Fin 6) (Fin 6) ℝ} (hg : g ∈ orthD D) :
    ginv D g * g = 1 := by
  have hg' : gᵀ * (formMat D * g) = formMat D := by
    rw [← Matrix.mul_assoc]
    exact hg
  unfold ginv
  simp only [Matrix.mul_assoc]
  rw [hg', formMat_mul_self]

theorem mul_ginv {D : Finset (Fin 6)} {g : Matrix (Fin 6) (Fin 6) ℝ} (hg : g ∈ orthD D) :
    g * ginv D g = 1 := by
  rw [← Matrix.inv_eq_left_inv (ginv_mul hg)]
  exact Matrix.mul_nonsing_inv g (Matrix.isUnit_det_of_left_inverse (ginv_mul hg))

theorem ginv_one (D : Finset (Fin 6)) : ginv D 1 = 1 := by
  unfold ginv
  rw [Matrix.transpose_one, Matrix.mul_one, formMat_mul_self]

/-- The group keeps the form. -/
theorem formD_orth {D : Finset (Fin 6)} {g : Matrix (Fin 6) (Fin 6) ℝ} (hg : g ∈ orthD D)
    (x y : Fin 6 → ℝ) : formD D (g *ᵥ x) (g *ᵥ y) = formD D x y := by
  have hg' : gᵀ * formMat D * g = formMat D := hg
  unfold formD
  calc (g *ᵥ x) ⬝ᵥ (formMat D *ᵥ (g *ᵥ y))
      = (x ᵥ* gᵀ) ⬝ᵥ (formMat D *ᵥ (g *ᵥ y)) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (gᵀ *ᵥ (formMat D *ᵥ (g *ᵥ y))) := (Matrix.dotProduct_mulVec x gᵀ _).symm
    _ = x ⬝ᵥ ((gᵀ * formMat D * g) *ᵥ y) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = x ⬝ᵥ (formMat D *ᵥ y) := by rw [hg']

/-- **For every `g` keeping the form, `g L g⁻¹ x` is orthogonal to a nonzero null `x` and timelike.** -/
theorem conj_L_null {h k : Fin 5} (hk : h ≠ k) {g : Matrix (Fin 6) (Fin 6) ℝ}
    (hg : g ∈ orthD {h.succ, k.succ}) {x : Fin 6 → ℝ} (hx : x ≠ 0)
    (hnull : formD {h.succ, k.succ} x x = 0) :
    formD {h.succ, k.succ} x (g *ᵥ (Lmat h k *ᵥ (ginv {h.succ, k.succ} g *ᵥ x))) = 0 ∧
      formD {h.succ, k.succ} (g *ᵥ (Lmat h k *ᵥ (ginv {h.succ, k.succ} g *ᵥ x)))
        (g *ᵥ (Lmat h k *ᵥ (ginv {h.succ, k.succ} g *ᵥ x))) < 0 := by
  obtain ⟨y, hy⟩ : ∃ y, ginv {h.succ, k.succ} g *ᵥ x = y := ⟨_, rfl⟩
  have hxy : x = g *ᵥ y := by
    rw [← hy, Matrix.mulVec_mulVec, mul_ginv hg, Matrix.one_mulVec]
  rw [hy]
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx
    rw [hxy, h0, Matrix.mulVec_zero]
  have hynull : formD {h.succ, k.succ} y y = 0 := by
    rw [← formD_orth hg, ← hxy]
    exact hnull
  constructor
  · rw [hxy, formD_orth hg]
    exact (Markings.form_L hk y).1
  · rw [formD_orth hg]
    exact Markings.form_L_neg hk hy0 hynull

/-- **Two timelike vectors orthogonal to a nonzero null vector are not orthogonal to each other** (the
quotient `x^⊥/ℝx` has one negative direction): if `(u, v) = 0`, a nonzero combination `αx + βu + γv` with
vanishing marked coordinates has `(w, w) = β²(u,u) + γ²(v,v) ≤ 0` and `(w, w) ≥ 0`, which forces it to be zero. -/
theorem timelike_pair {h k : Fin 5} (hk : h ≠ k) {x u v : Fin 6 → ℝ} (hx : x ≠ 0)
    (hnull : formD {h.succ, k.succ} x x = 0) (hxu : formD {h.succ, k.succ} x u = 0)
    (hxv : formD {h.succ, k.succ} x v = 0) (hu : formD {h.succ, k.succ} u u < 0)
    (hv : formD {h.succ, k.succ} v v < 0) : formD {h.succ, k.succ} u v ≠ 0 := by
  intro huv
  have hne : h.succ ≠ k.succ := fun e => hk (Fin.succ_injective _ e)
  obtain ⟨c, hc0, hc⟩ : ∃ c : Fin 3 → ℝ, c ≠ 0 ∧
      (!![x h.succ, u h.succ, v h.succ; x k.succ, u k.succ, v k.succ; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ c = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.2 (Matrix.det_eq_zero_of_row_eq_zero 2 fun j => by
      fin_cases j <;> simp)
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
  set w : Fin 6 → ℝ := c 0 • x + c 1 • u + c 2 • v with hw
  have hwa : ∀ a, w a = c 0 * x a + c 1 * u a + c 2 * v a := fun a => by
    simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hwh : w h.succ = 0 := by
    rw [hwa]
    linear_combination e0
  have hwk : w k.succ = 0 := by
    rw [hwa]
    linear_combination e1
  have hfull : formD {h.succ, k.succ} w w =
      c 0 ^ 2 * formD {h.succ, k.succ} x x + c 1 ^ 2 * formD {h.succ, k.succ} u u +
        c 2 ^ 2 * formD {h.succ, k.succ} v v + 2 * c 0 * c 1 * formD {h.succ, k.succ} x u +
        2 * c 0 * c 2 * formD {h.succ, k.succ} x v + 2 * c 1 * c 2 * formD {h.succ, k.succ} u v := by
    simp only [Markings.formD_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hwa]
    ring
  have hexp : formD {h.succ, k.succ} w w =
      c 1 ^ 2 * formD {h.succ, k.succ} u u + c 2 ^ 2 * formD {h.succ, k.succ} v v := by
    rw [hfull, hnull, hxu, hxv, huv]
    ring
  have hmin : minusSq {h.succ, k.succ} w = 0 := by
    rw [Markings.minusSq, Finset.sum_pair hne, hwh, hwk]
    ring
  have hww : formD {h.succ, k.succ} w w = plusSq {h.succ, k.succ} w := by
    rw [Markings.formD_self, hmin, sub_zero]
  have hplus : 0 ≤ plusSq {h.succ, k.succ} w := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hA : c 1 ^ 2 * formD {h.succ, k.succ} u u ≤ 0 := by nlinarith [sq_nonneg (c 1)]
  have hB : c 2 ^ 2 * formD {h.succ, k.succ} v v ≤ 0 := by nlinarith [sq_nonneg (c 2)]
  have hsum : 0 ≤ c 1 ^ 2 * formD {h.succ, k.succ} u u + c 2 ^ 2 * formD {h.succ, k.succ} v v := by
    rw [← hexp, hww]
    exact hplus
  have hA0 : c 1 ^ 2 * formD {h.succ, k.succ} u u = 0 := by linarith
  have hB0 : c 2 ^ 2 * formD {h.succ, k.succ} v v = 0 := by linarith
  have h1 : c 1 = 0 := by
    rcases mul_eq_zero.1 hA0 with h | h
    · exact (pow_eq_zero_iff two_ne_zero).1 h
    · exact absurd h hu.ne
  have h2 : c 2 = 0 := by
    rcases mul_eq_zero.1 hB0 with h | h
    · exact (pow_eq_zero_iff two_ne_zero).1 h
    · exact absurd h hv.ne
  have hplus0 : plusSq {h.succ, k.succ} w = 0 := by
    rw [← hww, hexp, h1, h2]
    ring
  have hw0 : ∀ a, w a = 0 := by
    intro a
    by_cases ha : a ∈ ({h.succ, k.succ} : Finset (Fin 6))
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact hwh
      · rw [Finset.mem_singleton.1 ha']
        exact hwk
    · have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (w b))).1 hplus0 a
        (Finset.mem_compl.2 ha)
      exact (pow_eq_zero_iff two_ne_zero).1 hsq
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := Function.ne_iff.1 hx
  have h0 : c 0 = 0 := by
    have hwa0 := hw0 a
    rw [hwa, h1, h2, zero_mul, zero_mul, add_zero, add_zero] at hwa0
    exact (mul_eq_zero.1 hwa0).resolve_right ha
  apply hc0
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- **The inner product of `Lx` and `gLg⁻¹x` never vanishes** on the group, for a nonzero null `x`. -/
theorem conj_L_ne_zero {h k : Fin 5} (hk : h ≠ k) {g : Matrix (Fin 6) (Fin 6) ℝ}
    (hg : g ∈ orthD {h.succ, k.succ}) {x : Fin 6 → ℝ} (hx : x ≠ 0)
    (hnull : formD {h.succ, k.succ} x x = 0) :
    formD {h.succ, k.succ} (Lmat h k *ᵥ x) (g *ᵥ (Lmat h k *ᵥ (ginv {h.succ, k.succ} g *ᵥ x))) ≠ 0 := by
  obtain ⟨h1, h2⟩ := conj_L_null hk hg hx hnull
  exact timelike_pair hk hx hnull (Markings.form_L hk x).1 h1 (Markings.form_L_neg hk hx hnull) h2

/-- **On the connected component of the identity of the group of the marked form the sign is kept**:
`(Lx, gLg⁻¹x) < 0` for every `g` in it and every null `x` with `|x₊| = |x₋| = 1`. -/
theorem time_orientation {h k : Fin 5} (hk : h ≠ k) {x : Fin 6 → ℝ}
    (hp : plusSq {h.succ, k.succ} x = 1) (hm : minusSq {h.succ, k.succ} x = 1)
    {g : Matrix (Fin 6) (Fin 6) ℝ} (hg : g ∈ connectedComponentIn (orthD {h.succ, k.succ}) 1) :
    formD {h.succ, k.succ} (Lmat h k *ᵥ x) (g *ᵥ (Lmat h k *ᵥ (ginv {h.succ, k.succ} g *ᵥ x))) < 0 := by
  have hnull : formD {h.succ, k.succ} x x = 0 := Markings.unit_halves_null _ hp hm
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, Markings.minusSq] at hm
    simp at hm
  let f : Matrix (Fin 6) (Fin 6) ℝ → ℝ := fun g =>
    (Lmat h k *ᵥ x) ⬝ᵥ (formMat {h.succ, k.succ} *ᵥ (g *ᵥ (Lmat h k *ᵥ
      ((formMat {h.succ, k.succ} * gᵀ * formMat {h.succ, k.succ}) *ᵥ x))))
  have hf : Continuous f := by
    have hginv : Continuous fun g : Matrix (Fin 6) (Fin 6) ℝ =>
        formMat {h.succ, k.succ} * gᵀ * formMat {h.succ, k.succ} :=
      (continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul continuous_const
    have hb : Continuous fun g : Matrix (Fin 6) (Fin 6) ℝ => g *ᵥ (Lmat h k *ᵥ
        ((formMat {h.succ, k.succ} * gᵀ * formMat {h.succ, k.succ}) *ᵥ x)) :=
      continuous_id.matrix_mulVec (continuous_const.matrix_mulVec (hginv.matrix_mulVec continuous_const))
    exact continuous_const.dotProduct (continuous_const.matrix_mulVec hb)
  have hfg : ∀ g', f g' =
      formD {h.succ, k.succ} (Lmat h k *ᵥ x) (g' *ᵥ (Lmat h k *ᵥ (ginv {h.succ, k.succ} g' *ᵥ x))) :=
    fun g' => rfl
  have hf1 : f 1 = -1 := by
    rw [hfg, ginv_one, Matrix.one_mulVec, Matrix.one_mulVec, (Markings.form_L hk x).2, hm]
  have hne : ∀ g' ∈ connectedComponentIn (orthD {h.succ, k.succ}) 1, f g' ≠ 0 := fun g' hg' => by
    rw [hfg]
    exact conj_L_ne_zero hk (connectedComponentIn_subset _ _ hg') hx hnull
  rw [← hfg]
  by_contra hcon
  push_neg at hcon
  have h1mem : (1 : Matrix (Fin 6) (Fin 6) ℝ) ∈ connectedComponentIn (orthD {h.succ, k.succ}) 1 :=
    mem_connectedComponentIn (one_mem_orthD _)
  obtain ⟨g', hg', hfg'⟩ := isPreconnected_connectedComponentIn.intermediate_value h1mem hg
    hf.continuousOn ⟨by rw [hf1]; norm_num, hcon⟩
  exact hne g' hg' hfg'

/-- The reflection of the marked coordinate `h`. -/
def reflH (h : Fin 5) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun a => if a = h.succ then -1 else 1

theorem reflH_mem (h k : Fin 5) : reflH h ∈ orthD {h.succ, k.succ} := by
  show (reflH h)ᵀ * formMat {h.succ, k.succ} * reflH h = formMat {h.succ, k.succ}
  unfold reflH Markings.formMat
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  split_ifs <;> ring

theorem ginv_reflH (h k : Fin 5) : ginv {h.succ, k.succ} (reflH h) = reflH h := by
  unfold ginv reflH Markings.formMat
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  split_ifs <;> ring

theorem reflH_conj {h k : Fin 5} (hk : h ≠ k) (x : Fin 6 → ℝ) :
    reflH h *ᵥ (Lmat h k *ᵥ (reflH h *ᵥ x)) = -(Lmat h k *ᵥ x) := by
  have hne : k.succ ≠ h.succ := fun e => hk (Fin.succ_injective _ e).symm
  funext a
  simp only [reflH, Matrix.mulVec_diagonal, Markings.Lmat_mulVec, Pi.neg_apply]
  by_cases ha : a = h.succ
  · subst ha
    simp [hne, hne.symm]
  · by_cases hb : a = k.succ
    · subst hb
      simp [hne, hne.symm]
    · simp [ha, hb]

/-- **Off the identity component the sign is reversed**: the reflection of one marked coordinate keeps the
form and gives `(Lx, rLr⁻¹x) = |x₋|² > 0` for a nonzero null `x`. -/
theorem reflection_reverses {h k : Fin 5} (hk : h ≠ k) {x : Fin 6 → ℝ} (hx : x ≠ 0)
    (hnull : formD {h.succ, k.succ} x x = 0) :
    reflH h ∈ orthD {h.succ, k.succ} ∧
      0 < formD {h.succ, k.succ} (Lmat h k *ᵥ x)
        (reflH h *ᵥ (Lmat h k *ᵥ (ginv {h.succ, k.succ} (reflH h) *ᵥ x))) := by
  refine ⟨reflH_mem h k, ?_⟩
  rw [ginv_reflH, reflH_conj hk, formD_neg_right, (Markings.form_L hk x).2, neg_neg]
  exact (Markings.null_blocks _ hx hnull).1.trans_eq (Markings.null_blocks _ hx hnull).2

end Time

end ClosedDescription.MarkingsWalk
