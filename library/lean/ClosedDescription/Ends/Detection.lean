import Mathlib
import Problem.Graph
import Problem.Fixed
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Ends.Reference
import ClosedDescription.Ends.EndpointWeights

/-!
# One detection of a set of transitions: the shift and the residue of one simple pole

A transition of the walk on the eighty arrivals is a turn: an arrival and the arrival that follows it. The
transitions are exactly the entries one of the walk `B` (`entry_turn`, `entry_eq_one_iff`, `turnEquiv`).
Give the transitions of a set `T` the weight `w`: the walk `W_T(w)` (`weighted T w`). What detects `T` is the
system itself as it was earlier, or the other system; the two find the same simple pole of the walk, at
`u = 1/4`. `J` is the matrix of ones.

* **The share that the exchanges give.** The exchanges of the walk carry every transition to every
  transition (`exists_exchange`, `exists_turnMap_eq`), so a quantity on the transitions that they keep has one
  value (`eq_of_kept`); a share is `1/320` for each transition (`kept_eq_share`) and `|T|/320` for `T`
  (`kept_sum_share`).
* **The pole is simple.** The vector of ones is the eigenvector of the value `4` on both sides (`mulVec_ones`,
  `ones_vecMul`) and the only one: on the right by the maximum principle (at an arrival where a vector is
  greatest the four arrivals of its row have that value, and the walk reaches every arrival:
  `eq_smul_ones_of_mulVec`); on the left because the reversal of the walk carries it to its transpose
  (`B_reverse`, `eq_smul_ones_of_vecMul`).
* **The residue: what a second system finds.** With the uniform projector `P` (`uniformProj`): `B P = P B =
  4 P`, `P P = P`, `1 - B/4 + P` is invertible (`isUnit_quarter`), `(1 - uB)⁻¹ P = (1 - 4u)⁻¹ P`
  (`resolvent_mul_uniformProj`), and exactly `(1 - uB)⁻¹ = (u - 1/4)⁻¹ (-(1/320) J) + (1 - uB(1 - P))⁻¹ (1 - P)`
  with the second term regular at `1/4` (`resolvent_pole`, `residue_identity`): a simple pole with the residue
  `-(1/320) J` in `u` (`tendsto_residue`).
* **The shift: what the system itself finds.** If an eigenvalue `λ(j)` of `W_T(e^j)` and its eigenvector are
  differentiable at `0`, with `λ(0) = 4` and the vector of ones, then `λ'(0) = |T|/80` (`eigenvalue_rate`), and
  the zero `ζ = 1/λ` of `det (1 - u W_T(e^j))` (`det_law_zero`) moves at the rate `-ζ'(0)/ζ(0) = |T|/320`
  (`zero_rate`). The hypotheses hold for no weight and for the weight on all transitions (`weighted_empty`,
  `eigen_of_forall_mem`).
* **One denominator.** The entries of `W_T(w)` add up to `320 + (w - 1)|T|` (`sum_weighted`). With
  `K(u, j) = 1 - u W_T(e^j)` (`law`) and the vector of ones on both sides, `∂_u K` gives `-320`
  (`ones_dKu_ones`) and `∂_j K` at `u = 1/4` gives `-|T|/4` (`ones_dKj_ones`): the residue is `𝟙𝟙ᵀ` over the
  first (`residue_eq_div`), the movement of the zero is minus the second over the first (`shift_eq_div`).
* **The shift is the share.** `-ζ'(0)/ζ(0) = Σ_{τ∈T} f τ` for every share `f` that the exchanges keep
  (`shift_eq_share`). For the reference of a turn, the `296` transitions that do not start in it and the `60`
  of them along its line have the shares `296/320` and `60/320` (`share_outside`, `share_outsideAlong`); the
  second among the first is `60/296 = EndpointWeights.share 2` and the first among itself is `share 3`
  (`share_two_eq`, `share_three_eq`, `share_counts_two`, `share_counts_three`), and so are the shifts
  (`shift_ratio_eq_share_two`).

Thing: one transition of the walk and what detects it: the system itself as it was earlier, or the other system.
Unknown: what each of the two finds of a set of transitions.
Uses: `Problem.Graph` (`Flag`, `B`, `g`, `step`, `vEmpty`, `row_sums`, `column_sums`, `card_flag`); `Problem.Fixed.P7d_fixed_vectors`; `RestEnergy.Turn`, `Turn.target`, `card_turn`; `Reference` (`IsWalkExchange`, `IsWalkExchange.mul`, `translate`, `rename`, `isWalkExchange_translate`, `isWalkExchange_rename`, `translateTurn`, `renameTurn`, `target_translateTurn`, `target_renameTurn`, `exists_rename_translate`, `turnOf`, `turnOf_target`, `turn_ext`, `turnMap`, `turnMap_arrival`, `turnMap_target`, `turnMap_translate_rename`, `B_target`, `B_eq_one_iff`, `B_eq_zero_or_one`, `step_step`, `reference`, `counts_outside`); `EndpointWeights` (`share`, `share_three`, `onesM`, `Qproj`, `Nmat`, `resolvent_split`); Mathlib (matrices and their inverses, derivatives, limits).
Gives: `exists_exchange`, `eq_of_kept`, `kept_eq_share`, `kept_sum_share`; `eq_smul_ones_of_mulVec`, `eq_smul_ones_of_vecMul`; `isUnit_quarter`, `resolvent_mul_uniformProj`, `resolvent_pole`, `tendsto_residue`; `eigenvalue_rate`, `zero_rate`; `sum_weighted`, `ones_dKu_ones`, `ones_dKj_ones`, `residue_eq_div`, `shift_eq_div`; `shift_eq_share`, `share_two_eq`, `share_three_eq`.
-/

namespace ClosedDescription.Detection

open Problem.Graph
open scoped Matrix

noncomputable section

/-! ## The walk with a weight on a set of transitions -/

/-- The walk with the weight `w` on the transitions of `T`. -/
def weighted (T : Finset RestEnergy.Turn) (w : ℝ) : Matrix Flag Flag ℝ :=
  Matrix.of fun x y => if ∃ τ ∈ T, τ.target = x ∧ τ.1.1 = y then w * (B x y : ℝ) else (B x y : ℝ)

/-- The projector on the uniform distribution of the arrivals. -/
def uniformProj : Matrix Flag Flag ℝ := Matrix.of fun _ _ => (1 : ℝ) / (Fintype.card Flag : ℝ)

/-- The walk on the entries of the transitions of `T`, zero elsewhere: the derivative of the weighted walk in
the logarithm of the weight. -/
def marked (T : Finset RestEnergy.Turn) : Matrix Flag Flag ℝ :=
  Matrix.of fun x y => if ∃ τ ∈ T, τ.target = x ∧ τ.1.1 = y then (B x y : ℝ) else 0

/-- The law of the weighted walk, `K(u, j) = 1 - u W_T(e^j)`. -/
def law (T : Finset RestEnergy.Turn) (u j : ℝ) : Matrix Flag Flag ℝ :=
  1 - u • weighted T (Real.exp j)

/-- The walk with the projector of its pole taken out, `1 - u B (1 - P)`. -/
def offPole (u : ℝ) : Matrix Flag Flag ℝ :=
  1 - u • (B.map (Nat.cast : ℕ → ℝ) * (1 - uniformProj))

/-! ## Sums over the arrivals -/

theorem mulVec_apply_real (M : Matrix Flag Flag ℝ) (v : Flag → ℝ) (x : Flag) :
    (M *ᵥ v) x = ∑ y, M x y * v y := rfl

theorem vecMul_apply_real (v : Flag → ℝ) (M : Matrix Flag Flag ℝ) (y : Flag) :
    (v ᵥ* M) y = ∑ x, v x * M x y := rfl

theorem row_sum_real (x : Flag) : ∑ y, (B x y : ℝ) = 4 := by
  rw [← Nat.cast_sum, row_sums x]
  norm_num

theorem col_sum_real (y : Flag) : ∑ x, (B x y : ℝ) = 4 := by
  rw [← Nat.cast_sum, column_sums y]
  norm_num

theorem sum_const_flag (c : ℝ) : ∑ _x : Flag, c = 80 * c := by
  rw [Finset.sum_const, Finset.card_univ, card_flag, nsmul_eq_mul]
  norm_num

/-- The entries of the walk add up to `320`. -/
theorem sum_B : ∑ x, ∑ y, (B x y : ℝ) = 320 := by
  simp only [row_sum_real]
  rw [sum_const_flag]
  norm_num

/-- The columns of the walk add up to four. -/
theorem sum_B_mul (φ : Flag → ℝ) : ∑ x, ∑ y, (B x y : ℝ) * φ y = 4 * ∑ y, φ y := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, col_sum_real]

/-! ## The transitions are the entries one of the walk -/

/-- **The entry of a transition is one**: the arrival to which a turn leads can follow the arrival at which it
starts. -/
theorem entry_turn (τ : RestEnergy.Turn) : B τ.target τ.1.1 = 1 :=
  Reference.B_target τ

/-- **The transitions are exactly the entries one of the walk.** -/
theorem entry_eq_one_iff (x y : Flag) :
    B x y = 1 ↔ ∃ τ : RestEnergy.Turn, τ.target = x ∧ τ.1.1 = y := by
  constructor
  · intro h
    exact ⟨Reference.turnOf y x h, Reference.turnOf_target y x h, rfl⟩
  · rintro ⟨τ, rfl, rfl⟩
    exact entry_turn τ

/-- A transition is determined by its two arrivals. -/
theorem turn_injective : Function.Injective fun τ : RestEnergy.Turn => (τ.target, τ.1.1) :=
  fun _ _ h => Reference.turn_ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- The transitions and the entries one of the walk, one to one. -/
def turnEquiv : RestEnergy.Turn ≃ {p : Flag × Flag // B p.1 p.2 = 1} where
  toFun τ := ⟨(τ.target, τ.1.1), entry_turn τ⟩
  invFun p := Reference.turnOf p.1.2 p.1.1 p.2
  left_inv _ := Reference.turn_ext rfl (Reference.turnOf_target _ _ _)
  right_inv _ := Subtype.ext (Prod.ext (Reference.turnOf_target _ _ _) rfl)

/-! ## The share that the exchanges give directly -/

/-- **The exchanges of the walk carry every transition to every transition**: for two turns there is an
exchange of the walk that carries the arrival of the first to the arrival of the second and the arrival to
which the first leads to the arrival to which the second leads. -/
theorem exists_exchange (τ τ' : RestEnergy.Turn) :
    ∃ φ : Equiv.Perm Flag, Reference.IsWalkExchange φ ∧ φ τ.1.1 = τ'.1.1 ∧ φ τ.target = τ'.target := by
  obtain ⟨π, a, he⟩ := Reference.exists_rename_translate τ τ'
  refine ⟨Reference.translate a * Reference.rename π,
    (Reference.isWalkExchange_translate a).mul (Reference.isWalkExchange_rename π), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply]
    exact congrArg (fun e : RestEnergy.Turn => e.1.1) he
  · rw [Equiv.Perm.mul_apply]
    have h := congrArg RestEnergy.Turn.target he
    rw [Reference.target_translateTurn, Reference.target_renameTurn] at h
    exact h

/-- The same with the action of the exchanges on the turns: every turn is carried to every turn. -/
theorem exists_turnMap_eq (τ τ' : RestEnergy.Turn) :
    ∃ (φ : Equiv.Perm Flag) (hφ : Reference.IsWalkExchange φ), Reference.turnMap φ hφ τ = τ' := by
  obtain ⟨π, a, he⟩ := Reference.exists_rename_translate τ τ'
  exact ⟨_, _, (Reference.turnMap_translate_rename a π τ).trans he⟩

/-- A quantity on the transitions that every exchange of the walk keeps: whenever an exchange carries the two
arrivals of `τ` to those of `τ'`, the quantity has one value on `τ` and on `τ'`. -/
def KeptByExchanges {α : Type*} (f : RestEnergy.Turn → α) : Prop :=
  ∀ φ : Equiv.Perm Flag, Reference.IsWalkExchange φ → ∀ τ τ' : RestEnergy.Turn,
    φ τ.1.1 = τ'.1.1 → φ τ.target = τ'.target → f τ' = f τ

/-- Kept with the two arrivals is kept under the action of the exchanges on the turns. -/
theorem keptByExchanges_iff {α : Type*} (f : RestEnergy.Turn → α) :
    KeptByExchanges f ↔ ∀ (φ : Equiv.Perm Flag) (hφ : Reference.IsWalkExchange φ) (τ : RestEnergy.Turn),
      f (Reference.turnMap φ hφ τ) = f τ := by
  constructor
  · intro hf φ hφ τ
    exact hf φ hφ τ _ (Reference.turnMap_arrival φ hφ τ).symm (Reference.turnMap_target φ hφ τ).symm
  · intro hf φ hφ τ τ' h1 h2
    have hm : Reference.turnMap φ hφ τ = τ' :=
      Reference.turn_ext (by rw [Reference.turnMap_arrival, h1]) (by rw [Reference.turnMap_target, h2])
    rw [← hm]
    exact hf φ hφ τ

/-- **A quantity that every exchange of the walk keeps has one value on all transitions.** -/
theorem eq_of_kept {α : Type*} {f : RestEnergy.Turn → α} (hf : KeptByExchanges f) (τ τ' : RestEnergy.Turn) :
    f τ = f τ' := by
  obtain ⟨φ, hφ, h1, h2⟩ := exists_exchange τ τ'
  exact (hf φ hφ τ τ' h1 h2).symm

/-- The same for a quantity kept under the action of the exchanges on the turns. -/
theorem eq_of_turnMap_kept {α : Type*} {f : RestEnergy.Turn → α}
    (hf : ∀ (φ : Equiv.Perm Flag) (hφ : Reference.IsWalkExchange φ) (τ : RestEnergy.Turn),
      f (Reference.turnMap φ hφ τ) = f τ) (τ τ' : RestEnergy.Turn) : f τ = f τ' :=
  eq_of_kept ((keptByExchanges_iff f).2 hf) τ τ'

/-- **The share of every transition is `1/320`.** -/
theorem kept_eq_share {f : RestEnergy.Turn → ℝ} (hf : KeptByExchanges f) (hsum : ∑ τ, f τ = 1)
    (τ : RestEnergy.Turn) : f τ = 1 / 320 := by
  have h320 : ∑ σ : RestEnergy.Turn, f σ = 320 * f τ := by
    rw [Finset.sum_congr rfl fun σ _ => eq_of_kept hf σ τ, Finset.sum_const, Finset.card_univ,
      RestEnergy.card_turn, nsmul_eq_mul]
    norm_num
  rw [hsum] at h320
  linarith

/-- **The share of a set of transitions is its number over `320`.** -/
theorem kept_sum_share {f : RestEnergy.Turn → ℝ} (hf : KeptByExchanges f) (hsum : ∑ τ, f τ = 1)
    (T : Finset RestEnergy.Turn) : ∑ τ ∈ T, f τ = T.card / 320 := by
  rw [Finset.sum_congr rfl fun τ _ => kept_eq_share hf hsum τ, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## The pole is simple -/

/-- The walk as a real matrix: the vector of ones is its eigenvector on the right with the value `4`. -/
theorem mulVec_ones :
    B.map (Nat.cast : ℕ → ℝ) *ᵥ (fun _ => (1 : ℝ)) = (4 : ℝ) • fun _ => (1 : ℝ) := by
  funext x
  simp only [mulVec_apply_real, Matrix.map_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact row_sum_real x

/-- The vector of ones is the eigenvector of the walk on the left with the value `4`. -/
theorem ones_vecMul :
    (fun _ => (1 : ℝ)) ᵥ* B.map (Nat.cast : ℕ → ℝ) = (4 : ℝ) • fun _ => (1 : ℝ) := by
  funext y
  simp only [vecMul_apply_real, Matrix.map_apply, one_mul, Pi.smul_apply, smul_eq_mul, mul_one]
  exact col_sum_real y

/-- **Every eigenvector of the value `4` on the right is a multiple of the vector of ones.** The maximum
principle of `Problem.Fixed.P7d_fixed_vectors`, after a shift that makes the vector positive. -/
theorem eq_smul_ones_of_mulVec (v : Flag → ℝ) (hv : B.map (Nat.cast : ℕ → ℝ) *ᵥ v = (4 : ℝ) • v) :
    ∃ c : ℝ, v = c • fun _ => (1 : ℝ) := by
  obtain ⟨x0, -, hmin⟩ :=
    Finset.exists_min_image Finset.univ v ⟨((vEmpty, 0) : Flag), Finset.mem_univ _⟩
  have hpos : ∀ x, 0 ≤ v x - v x0 + 1 := fun x => by
    have := hmin x (Finset.mem_univ _)
    linarith
  have hne : (fun x => v x - v x0 + 1) ≠ 0 := by
    intro h
    have := congrFun h x0
    simp at this
  have hfix : ∀ x, v x - v x0 + 1 = (1 / 4 : ℝ) * ∑ y, (B x y : ℝ) * (v y - v x0 + 1) := by
    intro x
    have hx := congrFun hv x
    rw [mulVec_apply_real, Pi.smul_apply, smul_eq_mul] at hx
    simp only [Matrix.map_apply] at hx
    have e : ∑ y, (B x y : ℝ) * (v y - v x0 + 1) =
        ∑ y, (B x y : ℝ) * v y - (v x0 - 1) * ∑ y, (B x y : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e, hx, row_sum_real]
    ring
  obtain ⟨-, c, hc⟩ :=
    Problem.Fixed.P7d_fixed_vectors (fun x => v x - v x0 + 1) hpos hne (1 / 4) (by norm_num) hfix
  refine ⟨c + v x0 - 1, funext fun x => ?_⟩
  have := hc x
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  linarith

/-- The reversal of the walk: an arrival is carried to the arrival at the other end of its line, reached
along the same line. -/
def reverse : Equiv.Perm Flag where
  toFun x := (step x.1 x.2, x.2)
  invFun x := (step x.1 x.2, x.2)
  left_inv x := Prod.ext (Reference.step_step x.1 x.2) rfl
  right_inv x := Prod.ext (Reference.step_step x.1 x.2) rfl

theorem reverse_apply (x : Flag) : reverse x = (step x.1 x.2, x.2) := rfl

theorem reverse_reverse (x : Flag) : reverse (reverse x) = x :=
  Prod.ext (Reference.step_step x.1 x.2) rfl

/-- **The reversal carries the walk to its transpose**: `B (ρ y) (ρ x) = B x y`. -/
theorem B_reverse (x y : Flag) : B (reverse y) (reverse x) = B x y := by
  have key : B (reverse y) (reverse x) = 1 ↔ B x y = 1 := by
    rw [Reference.B_eq_one_iff, Reference.B_eq_one_iff]
    show (y.2 ≠ x.2 ∧ symmDiff y.1.1 (g y.2) = symmDiff (symmDiff x.1.1 (g x.2)) (g y.2)) ↔
      (x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2))
    rw [symmDiff_left_inj]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Ne.symm h1, ?_⟩
      rw [h2, symmDiff_symmDiff_cancel_right]
    · rintro ⟨h1, h2⟩
      refine ⟨Ne.symm h1, ?_⟩
      rw [h2, symmDiff_symmDiff_cancel_right]
  rcases Reference.B_eq_zero_or_one x y with h | h
  · rcases Reference.B_eq_zero_or_one (reverse y) (reverse x) with h' | h'
    · rw [h, h']
    · exact absurd (key.1 h') (by rw [h]; decide)
  · rw [h]
    exact key.2 h

/-- **Every eigenvector of the value `4` on the left is a multiple of the vector of ones**: the reversal
carries it to an eigenvector on the right. -/
theorem eq_smul_ones_of_vecMul (v : Flag → ℝ) (hv : v ᵥ* B.map (Nat.cast : ℕ → ℝ) = (4 : ℝ) • v) :
    ∃ c : ℝ, v = c • fun _ => (1 : ℝ) := by
  have hw : B.map (Nat.cast : ℕ → ℝ) *ᵥ (fun x => v (reverse x)) = (4 : ℝ) • fun x => v (reverse x) := by
    funext x
    have hx := congrFun hv (reverse x)
    rw [vecMul_apply_real, Pi.smul_apply, smul_eq_mul] at hx
    simp only [mulVec_apply_real, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ y, (B.map (Nat.cast : ℕ → ℝ)) x y * v (reverse y) =
        ∑ z, v z * (B.map (Nat.cast : ℕ → ℝ)) z (reverse x) := by
      refine Fintype.sum_equiv reverse _ _ (fun y => ?_)
      simp only [Matrix.map_apply, B_reverse]
      ring
    rw [h1, hx]
  obtain ⟨c, hc⟩ := eq_smul_ones_of_mulVec _ hw
  refine ⟨c, funext fun z => ?_⟩
  have h := congrFun hc (reverse z)
  simp only [reverse_reverse, Pi.smul_apply, smul_eq_mul, mul_one] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  exact h

/-! ## The residue: what a second system finds -/

theorem uniformProj_apply (x y : Flag) : uniformProj x y = 1 / 80 := by
  simp only [uniformProj, Matrix.of_apply, card_flag]
  norm_num

/-- `B P = 4 P`. -/
theorem B_mul_uniformProj : B.map (Nat.cast : ℕ → ℝ) * uniformProj = (4 : ℝ) • uniformProj := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.map_apply, uniformProj_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, row_sum_real]

/-- `P B = 4 P`. -/
theorem uniformProj_mul_B : uniformProj * B.map (Nat.cast : ℕ → ℝ) = (4 : ℝ) • uniformProj := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.map_apply, uniformProj_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, col_sum_real]
  ring

/-- `P P = P`. -/
theorem uniformProj_mul_self : uniformProj * uniformProj = uniformProj := by
  ext x y
  simp only [Matrix.mul_apply, uniformProj_apply]
  rw [sum_const_flag]
  norm_num

/-- **The pole is simple**: `1 - B/4 + P` is invertible. -/
theorem isUnit_quarter :
    IsUnit ((1 : Matrix Flag Flag ℝ) - (1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ) + uniformProj) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hNv : ((1 : Matrix Flag Flag ℝ) - (1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ) + uniformProj) *ᵥ v =
      v - (1 / 4 : ℝ) • (B.map (Nat.cast : ℕ → ℝ) *ᵥ v) + uniformProj *ᵥ v := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hoP : (fun _ => (1 : ℝ)) ᵥ* uniformProj = fun _ => (1 : ℝ) := by
    funext y
    rw [vecMul_apply_real]
    simp only [uniformProj_apply, one_mul]
    rw [sum_const_flag]
    norm_num
  have hoN : (fun _ => (1 : ℝ)) ᵥ*
      ((1 : Matrix Flag Flag ℝ) - (1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ) + uniformProj) =
      fun _ => (1 : ℝ) := by
    rw [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, ones_vecMul, hoP]
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the components of `v` add up to zero
  have hs : ∑ y, v y = 0 := by
    have h := congrArg (fun u => (fun _ => (1 : ℝ)) ⬝ᵥ u) hv
    simp only [dotProduct_zero] at h
    rw [Matrix.dotProduct_mulVec, hoN] at h
    simpa [dotProduct] using h
  have hPv : uniformProj *ᵥ v = 0 := by
    funext x
    rw [mulVec_apply_real, Pi.zero_apply]
    simp only [uniformProj_apply]
    rw [← Finset.mul_sum, hs, mul_zero]
  have hBv : B.map (Nat.cast : ℕ → ℝ) *ᵥ v = (4 : ℝ) • v := by
    rw [hNv, hPv, add_zero] at hv
    funext x
    have h := congrFun hv x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨c, hc⟩ := eq_smul_ones_of_mulVec v hBv
  have hc0 : c = 0 := by
    rw [hc] at hs
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hs
    rw [sum_const_flag] at hs
    linarith
  exact hv0 (by rw [hc, hc0, zero_smul])

/-- **The resolvent on the projector**: `(1 - uB)⁻¹ P = (1 - 4u)⁻¹ P`. -/
theorem resolvent_mul_uniformProj (u : ℝ) (hu : 4 * u ≠ 1)
    (hunit : IsUnit ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))) :
    ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹ * uniformProj =
      (1 - 4 * u)⁻¹ • uniformProj := by
  have hdet : IsUnit ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have h4 : (1 : ℝ) - 4 * u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have h1 : ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ)) * uniformProj =
      (1 - 4 * u) • uniformProj := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, B_mul_uniformProj, smul_smul, sub_smul, one_smul,
      mul_comm u 4]
  have h2 : uniformProj =
      (1 - 4 * u) • (((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹ * uniformProj) := by
    rw [← Matrix.mul_smul, ← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  calc ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹ * uniformProj
      = (1 - 4 * u)⁻¹ • ((1 - 4 * u) •
          (((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹ * uniformProj)) := by
        rw [smul_smul, inv_mul_cancel₀ h4, one_smul]
    _ = (1 - 4 * u)⁻¹ • uniformProj := by rw [← h2]

theorem offPole_eq (u : ℝ) :
    offPole u = 1 - u • B.map (Nat.cast : ℕ → ℝ) + (4 * u) • uniformProj := by
  rw [offPole, Matrix.mul_sub, Matrix.mul_one, B_mul_uniformProj, smul_sub, smul_smul, mul_comm u 4]
  abel

/-- At `u = 1/4` the walk with its pole taken out is the matrix `1 - B/4 + P`. -/
theorem offPole_quarter :
    offPole (1 / 4) = 1 - (1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ) + uniformProj := by
  rw [offPole_eq]
  norm_num

theorem isUnit_offPole_quarter : IsUnit (offPole (1 / 4)) := by
  rw [offPole_quarter]
  exact isUnit_quarter

/-- **The pole of the resolvent, exactly**: for `u ≠ 1/4` at which `1 - uB(1 - P)` is invertible,
`(1 - uB)⁻¹ = (u - 1/4)⁻¹ (-(1/320) J) + (1 - uB(1 - P))⁻¹ (1 - P)`. The second term is regular at `1/4`
(`isUnit_offPole_quarter`). -/
theorem resolvent_pole (u : ℝ) (hu : u ≠ 1 / 4) (hN : IsUnit (offPole u)) :
    ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹ =
      (u - 1 / 4)⁻¹ • (-(1 / 320 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ)) +
        (offPole u)⁻¹ * (1 - uniformProj) := by
  have : Nonempty Flag := ⟨(vEmpty, 0)⟩
  have hQ : (EndpointWeights.Qproj : Matrix Flag Flag ℝ) = uniformProj := by
    ext x y
    simp [EndpointWeights.Qproj, EndpointWeights.onesM, uniformProj]
  have hrow : ((1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ)) * EndpointWeights.onesM =
      EndpointWeights.onesM := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, EndpointWeights.onesM,
      Matrix.of_apply, smul_eq_mul, mul_one]
    rw [← Finset.mul_sum, row_sum_real]
    norm_num
  have hcol : EndpointWeights.onesM * ((1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ)) =
      EndpointWeights.onesM := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, EndpointWeights.onesM,
      Matrix.of_apply, smul_eq_mul, one_mul]
    rw [← Finset.mul_sum, col_sum_real]
    norm_num
  have hzP : (4 * u) • ((1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ)) = u • B.map (Nat.cast : ℕ → ℝ) := by
    rw [smul_smul, show (4 * u * (1 / 4) : ℝ) = u by ring]
  have hNmat : EndpointWeights.Nmat ((1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ)) (4 * u) = offPole u := by
    rw [EndpointWeights.Nmat, smul_sub, hzP, hQ, offPole_eq]
    abel
  have hz : (4 * u : ℝ) ≠ 1 := fun h => hu (by linarith)
  have hdet : IsUnit (EndpointWeights.Nmat ((1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ)) (4 * u)).det := by
    rw [hNmat]
    exact (Matrix.isUnit_iff_isUnit_det _).1 hN
  have hsplit := EndpointWeights.resolvent_split ((1 / 4 : ℝ) • B.map (Nat.cast : ℕ → ℝ)) hrow hcol
    (4 * u) hz hdet
  rw [hzP, hNmat, hQ] at hsplit
  rw [hsplit]
  congr 1
  ext x y
  simp only [Matrix.smul_apply, uniformProj_apply, Matrix.of_apply, smul_eq_mul]
  rw [show (1 : ℝ) - 4 * u = -4 * (u - 1 / 4) by ring, mul_inv]
  ring

/-- **The residue, exactly**: `(u - 1/4)(1 - uB)⁻¹ = -(1/320) J + (u - 1/4)(1 - uB(1 - P))⁻¹ (1 - P)`. -/
theorem residue_identity (u : ℝ) (hu : u ≠ 1 / 4) (hN : IsUnit (offPole u)) :
    (u - 1 / 4) • ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹ =
      -(1 / 320 : ℝ) • (Matrix.of fun _ _ : Flag => (1 : ℝ)) +
        (u - 1 / 4) • ((offPole u)⁻¹ * (1 - uniformProj)) := by
  rw [resolvent_pole u hu hN, smul_add]
  congr 1
  rw [smul_smul (u - 1 / 4) (u - 1 / 4)⁻¹, mul_inv_cancel₀ (sub_ne_zero.2 hu), one_smul]

/-- **The simple pole and its residue**: `(u - 1/4)(1 - uB)⁻¹ → -(1/320) J` as `u → 1/4`, `u ≠ 1/4`. -/
theorem tendsto_residue :
    Filter.Tendsto (fun u : ℝ => (u - 1 / 4) • ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹)
      (nhdsWithin (1 / 4) {1 / 4}ᶜ) (nhds (-(1 / 320 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ))) := by
  have hc : Continuous offPole := by
    show Continuous fun u : ℝ => (1 : Matrix Flag Flag ℝ) - u • (B.map (Nat.cast : ℕ → ℝ) * (1 - uniformProj))
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hdet4 : (offPole (1 / 4)).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 isUnit_offPole_quarter)
  have hev : ∀ᶠ u in nhds (1 / 4 : ℝ), (offPole u).det ≠ 0 :=
    hc.matrix_det.continuousAt.eventually_ne hdet4
  have hinv : ContinuousAt (fun u => (offPole u)⁻¹) (1 / 4) := by
    have h1 : ContinuousAt Ring.inverse (offPole (1 / 4)).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet4
    exact (continuousAt_matrix_inv _ h1).comp hc.continuousAt
  have hreg : Filter.Tendsto (fun u : ℝ => (u - 1 / 4) • ((offPole u)⁻¹ * (1 - uniformProj)))
      (nhds (1 / 4)) (nhds 0) := by
    have ha : Filter.Tendsto (fun u : ℝ => u - 1 / 4) (nhds (1 / 4)) (nhds 0) := by
      have hcont : Continuous fun u : ℝ => u - 1 / 4 := continuous_id.sub continuous_const
      have := hcont.tendsto (1 / 4 : ℝ)
      simpa using this
    have hb : Filter.Tendsto (fun u => (offPole u)⁻¹ * (1 - uniformProj)) (nhds (1 / 4))
        (nhds ((offPole (1 / 4))⁻¹ * (1 - uniformProj))) :=
      (hinv.mul continuousAt_const).tendsto
    have := ha.smul hb
    rwa [zero_smul] at this
  have hlim : Filter.Tendsto
      (fun u : ℝ => -(1 / 320 : ℝ) • (Matrix.of fun _ _ : Flag => (1 : ℝ)) +
        (u - 1 / 4) • ((offPole u)⁻¹ * (1 - uniformProj)))
      (nhdsWithin (1 / 4) {1 / 4}ᶜ) (nhds (-(1 / 320 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ))) := by
    have h0 : Filter.Tendsto (fun _ : ℝ => -(1 / 320 : ℝ) • (Matrix.of fun _ _ : Flag => (1 : ℝ)))
        (nhds (1 / 4)) (nhds (-(1 / 320 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ))) :=
      tendsto_const_nhds
    have := h0.add hreg
    rw [add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine hlim.congr' ?_
  have hev' : ∀ᶠ u in nhdsWithin (1 / 4 : ℝ) {1 / 4}ᶜ, (offPole u).det ≠ 0 := nhdsWithin_le_nhds hev
  filter_upwards [hev', self_mem_nhdsWithin] with u hd hu
  have hu' : u ≠ 1 / 4 := hu
  exact (residue_identity u hu' ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))).symm

/-! ## The shift: what the system itself finds -/

/-- The weighted walk is the walk plus `w - 1` times the walk on the transitions of `T`. -/
theorem weighted_eq (T : Finset RestEnergy.Turn) (w : ℝ) :
    weighted T w = B.map (Nat.cast : ℕ → ℝ) + (w - 1) • marked T := by
  ext x y
  simp only [weighted, marked, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- With the weight one the weighted walk is the walk. -/
theorem weighted_one (T : Finset RestEnergy.Turn) : weighted T 1 = B.map (Nat.cast : ℕ → ℝ) := by
  rw [weighted_eq, sub_self, zero_smul, add_zero]

theorem weighted_one_apply (T : Finset RestEnergy.Turn) (x y : Flag) : weighted T 1 x y = (B x y : ℝ) := by
  rw [weighted_one, Matrix.map_apply]

/-- With no transition weighted the weighted walk is the walk. -/
theorem weighted_empty (w : ℝ) : weighted ∅ w = B.map (Nat.cast : ℕ → ℝ) := by
  ext x y
  simp [weighted]

/-- With every transition weighted the weighted walk is `w B`. -/
theorem weighted_of_forall_mem (T : Finset RestEnergy.Turn) (hT : ∀ τ, τ ∈ T) (w : ℝ) :
    weighted T w = w • B.map (Nat.cast : ℕ → ℝ) := by
  ext x y
  by_cases h : ∃ τ ∈ T, τ.target = x ∧ τ.1.1 = y
  · simp only [weighted, Matrix.of_apply, ite_eq_left h, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  · have h0 : B x y = 0 := by
      rcases Reference.B_eq_zero_or_one x y with h0 | h1
      · exact h0
      · obtain ⟨τ, hτ⟩ := (entry_eq_one_iff x y).1 h1
        exact absurd ⟨τ, hT τ, hτ⟩ h
    simp only [weighted, Matrix.of_apply, ite_eq_right h, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      h0, Nat.cast_zero, mul_zero]

/-- With every transition weighted by `e^j` the vector of ones is an eigenvector with the value `4 e^j`. -/
theorem eigen_of_forall_mem (T : Finset RestEnergy.Turn) (hT : ∀ τ, τ ∈ T) (j : ℝ) :
    weighted T (Real.exp j) *ᵥ (fun _ => (1 : ℝ)) = (4 * Real.exp j) • fun _ => (1 : ℝ) := by
  rw [weighted_of_forall_mem T hT, Matrix.smul_mulVec, mulVec_ones, smul_smul, mul_comm]

/-- An entry of the walk on the transitions of `T` is one on the transitions of `T` and zero elsewhere. -/
theorem marked_apply_eq (T : Finset RestEnergy.Turn) (x y : Flag) :
    marked T x y =
      if (x, y) ∈ T.image (fun τ : RestEnergy.Turn => (τ.target, τ.1.1)) then 1 else 0 := by
  have hmem : (x, y) ∈ T.image (fun τ : RestEnergy.Turn => (τ.target, τ.1.1)) ↔
      ∃ τ ∈ T, τ.target = x ∧ τ.1.1 = y := by
    simp only [Finset.mem_image, Prod.mk.injEq]
  by_cases h : ∃ τ ∈ T, τ.target = x ∧ τ.1.1 = y
  · simp only [marked, Matrix.of_apply, ite_eq_left h, ite_eq_left (hmem.2 h)]
    obtain ⟨τ, -, rfl, rfl⟩ := h
    rw [entry_turn, Nat.cast_one]
  · simp only [marked, Matrix.of_apply, ite_eq_right h, ite_eq_right (fun h' => h (hmem.1 h'))]

/-- **The entries of the walk on the transitions of `T` add up to `|T|`.** -/
theorem sum_marked (T : Finset RestEnergy.Turn) : ∑ x, ∑ y, marked T x y = (T.card : ℝ) := by
  have h1 : ∑ x, ∑ y, marked T x y =
      ∑ p : Flag × Flag,
        (if p ∈ T.image (fun τ : RestEnergy.Turn => (τ.target, τ.1.1)) then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type (fun p : Flag × Flag =>
      if p ∈ T.image (fun τ : RestEnergy.Turn => (τ.target, τ.1.1)) then (1 : ℝ) else 0)]
    simp only [marked_apply_eq]
  rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_image_of_injective T turn_injective]

/-- **The rate of the eigenvalue.** If an eigenvalue `λ(j)` of the walk weighted by `e^j` on `T` and its
eigenvector `v(j)` are differentiable at `0` (each component), with `λ(0) = 4` and `v(0)` the vector of ones,
then `λ'(0) = |T|/80`. -/
theorem eigenvalue_rate_of_components (T : Finset RestEnergy.Turn) (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : ∀ x, DifferentiableAt ℝ (fun j => v j x) 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    deriv lam 0 = T.card / 80 := by
  have hvd : ∀ x, HasDerivAt (fun j => v j x) (deriv (fun j => v j x) 0) 0 :=
    fun x => (hv x).hasDerivAt
  have hv0' : ∀ y, v 0 y = 1 := fun y => congrFun hv0 y
  -- every entry of the weighted walk is differentiable, with the derivative of `marked`
  have hentry : ∀ x y, HasDerivAt (fun j => weighted T (Real.exp j) x y) (marked T x y) 0 := by
    intro x y
    have e : (fun j => weighted T (Real.exp j) x y) =
        fun j => (B x y : ℝ) + (Real.exp j - 1) * marked T x y := by
      funext j
      rw [weighted_eq]
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    have h1 : HasDerivAt (fun j => Real.exp j - 1) (Real.exp 0 - 0) 0 :=
      (Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 1)
    have h2 := (hasDerivAt_const (0 : ℝ) (B x y : ℝ)).add (h1.mul_const (marked T x y))
    exact h2.congr_deriv (by rw [Real.exp_zero]; ring)
  -- the equation summed over the eighty components
  have hL : HasDerivAt (fun j => ∑ x, ∑ y, weighted T (Real.exp j) x y * v j y)
      (∑ x, ∑ y, (marked T x y * v 0 y + weighted T (Real.exp 0) x y * deriv (fun j => v j y) 0)) 0 :=
    HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (hentry x y).fun_mul (hvd y)
  have hR : HasDerivAt (fun j => ∑ x, lam j * v j x)
      (∑ x, (deriv lam 0 * v 0 x + lam 0 * deriv (fun j => v j x) 0)) 0 :=
    HasDerivAt.fun_sum fun x _ => hlam.hasDerivAt.fun_mul (hvd x)
  have heq : (fun j => ∑ x, lam j * v j x) =ᶠ[nhds 0]
      fun j => ∑ x, ∑ y, weighted T (Real.exp j) x y * v j y := by
    filter_upwards [heig] with j hj
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := congrFun hj x
    rw [mulVec_apply_real, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hu := (hL.congr_of_eventuallyEq heq).unique hR
  have hLval : ∑ x, ∑ y, (marked T x y * v 0 y + weighted T (Real.exp 0) x y * deriv (fun j => v j y) 0) =
      T.card + 4 * ∑ y, deriv (fun j => v j y) 0 := by
    simp only [hv0', mul_one, Real.exp_zero, weighted_one_apply, Finset.sum_add_distrib]
    rw [sum_marked, sum_B_mul]
  have hRval : ∑ x, (deriv lam 0 * v 0 x + lam 0 * deriv (fun j => v j x) 0) =
      80 * deriv lam 0 + 4 * ∑ x, deriv (fun j => v j x) 0 := by
    simp only [hv0', mul_one, hlam0, Finset.sum_add_distrib]
    rw [sum_const_flag, ← Finset.mul_sum]
  rw [hLval, hRval] at hu
  linarith

/-- **The rate of the eigenvalue**, for an eigenvector differentiable at `0` as a vector: `λ'(0) = |T|/80`. -/
theorem eigenvalue_rate (T : Finset RestEnergy.Turn) (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : DifferentiableAt ℝ v 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    deriv lam 0 = T.card / 80 :=
  eigenvalue_rate_of_components T lam v hlam (differentiableAt_pi.1 hv) hlam0 hv0 heig

/-- The zero `ζ = 1/λ` moves by `ζ'(0) = -|T|/1280`. -/
theorem deriv_zero_eq (T : Finset RestEnergy.Turn) (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : DifferentiableAt ℝ v 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    deriv (fun j => 1 / lam j) 0 = -(T.card : ℝ) / 1280 := by
  have h1 := eigenvalue_rate T lam v hlam hv hlam0 hv0 heig
  have h2 : HasDerivAt (fun j => (lam j)⁻¹) (-(deriv lam 0) / (lam 0) ^ 2) 0 :=
    hlam.hasDerivAt.inv (by rw [hlam0]; norm_num)
  have h3 : (fun j => 1 / lam j) = fun j => (lam j)⁻¹ := funext fun j => one_div (lam j)
  rw [h3, h2.deriv, h1, hlam0]
  ring

/-- **The rate of the zero**: for the zero `ζ(j) = 1/λ(j)`, `-ζ'(0)/ζ(0) = |T|/320`. -/
theorem zero_rate (T : Finset RestEnergy.Turn) (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : DifferentiableAt ℝ v 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    -(deriv (fun j => 1 / lam j) 0) / (1 / lam 0) = T.card / 320 := by
  rw [deriv_zero_eq T lam v hlam hv hlam0 hv0 heig, hlam0]
  ring

/-- An eigenvalue `l ≠ 0` of `W` with an eigenvector gives the zero `1/l` of `det (1 - u W)`. -/
theorem det_eq_zero_of_eigen (W : Matrix Flag Flag ℝ) (l : ℝ) (r : Flag → ℝ) (hl : l ≠ 0) (hr : r ≠ 0)
    (h : W *ᵥ r = l • r) : ((1 : Matrix Flag Flag ℝ) - (1 / l) • W).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨r, hr, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h, smul_smul, one_div, inv_mul_cancel₀ hl,
    one_smul, sub_self]

/-- **`ζ = 1/λ` is a zero of the determinant of the law** `det (1 - u W_T(e^j))`, for every `j` near `0`. -/
theorem det_law_zero (T : Finset RestEnergy.Turn) (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : DifferentiableAt ℝ v 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    ∀ᶠ j in nhds (0 : ℝ), (law T (1 / lam j) j).det = 0 := by
  have h1 : ∀ᶠ j in nhds (0 : ℝ), lam j ≠ 0 :=
    hlam.continuousAt.eventually_ne (by rw [hlam0]; norm_num)
  have h2 : ∀ᶠ j in nhds (0 : ℝ), v j ≠ 0 := by
    refine hv.continuousAt.eventually_ne ?_
    rw [hv0]
    intro h
    have := congrFun h ((vEmpty, 0) : Flag)
    norm_num at this
  filter_upwards [heig, h1, h2] with j hj hl hr
  exact det_eq_zero_of_eigen _ _ _ hl hr hj

/-! ## One denominator -/

/-- **One denominator, the sum**: the entries of the weighted walk add up to `320 + (w - 1)|T|`. -/
theorem sum_weighted (T : Finset RestEnergy.Turn) (w : ℝ) :
    ∑ x, ∑ y, weighted T w x y = 320 + (w - 1) * T.card := by
  have h : ∀ x y, weighted T w x y = (B x y : ℝ) + (w - 1) * marked T x y := by
    intro x y
    rw [weighted_eq]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_B, sum_marked]

/-- The derivative of the law in `u` at `j = 0` is `-B`. -/
theorem hasDerivAt_law_u (T : Finset RestEnergy.Turn) (u₀ : ℝ) (x y : Flag) :
    HasDerivAt (fun u => law T u 0 x y) (-(B x y : ℝ)) u₀ := by
  have e : (fun u => law T u 0 x y) = fun u => (1 : Matrix Flag Flag ℝ) x y - u * (B x y : ℝ) := by
    funext u
    rw [law, Real.exp_zero, weighted_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [e]
  exact (((hasDerivAt_id u₀).mul_const (B x y : ℝ)).const_sub ((1 : Matrix Flag Flag ℝ) x y)).congr_deriv
    (by ring)

/-- The derivative of the law in `j` at `u = 1/4`, `j = 0` is `-(1/4)` times the walk on `T`. -/
theorem hasDerivAt_law_j (T : Finset RestEnergy.Turn) (x y : Flag) :
    HasDerivAt (fun j => law T (1 / 4) j x y) (-(1 / 4) * marked T x y) 0 := by
  have e : (fun j => law T (1 / 4) j x y) =
      fun j => (1 : Matrix Flag Flag ℝ) x y - 1 / 4 * ((B x y : ℝ) + (Real.exp j - 1) * marked T x y) := by
    funext j
    rw [law, weighted_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  rw [e]
  have h1 : HasDerivAt (fun j => Real.exp j - 1) (Real.exp 0 - 0) 0 :=
    (Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 1)
  have h2 := (((hasDerivAt_const (0 : ℝ) (B x y : ℝ)).add (h1.mul_const (marked T x y))).const_mul
    (1 / 4 : ℝ)).const_sub ((1 : Matrix Flag Flag ℝ) x y)
  exact h2.congr_deriv (by rw [Real.exp_zero]; ring)

/-- **One denominator, the first**: for the derivative of the law in `u` at `j = 0` (at any `u`),
`𝟙ᵀ (∂_u K) 𝟙 = -320`. -/
theorem ones_dKu_ones (T : Finset RestEnergy.Turn) (u₀ : ℝ) (D : Matrix Flag Flag ℝ)
    (hD : ∀ x y, HasDerivAt (fun u => law T u 0 x y) (D x y) u₀) :
    (fun _ => (1 : ℝ)) ⬝ᵥ (D *ᵥ fun _ => (1 : ℝ)) = -320 := by
  have hDe : ∀ x y, D x y = -(B x y : ℝ) := fun x y => (hD x y).unique (hasDerivAt_law_u T u₀ x y)
  simp only [dotProduct, mulVec_apply_real, hDe, one_mul, mul_one, Finset.sum_neg_distrib, sum_B]

/-- **One denominator, the second**: for the derivative of the law in `j` at `u = 1/4`, `j = 0`,
`𝟙ᵀ (∂_j K) 𝟙 = -|T|/4`. -/
theorem ones_dKj_ones (T : Finset RestEnergy.Turn) (E : Matrix Flag Flag ℝ)
    (hE : ∀ x y, HasDerivAt (fun j => law T (1 / 4) j x y) (E x y) 0) :
    (fun _ => (1 : ℝ)) ⬝ᵥ (E *ᵥ fun _ => (1 : ℝ)) = -(T.card : ℝ) / 4 := by
  have hEe : ∀ x y, E x y = -(1 / 4) * marked T x y :=
    fun x y => (hE x y).unique (hasDerivAt_law_j T x y)
  simp only [dotProduct, mulVec_apply_real, hEe, one_mul, mul_one, ← Finset.mul_sum, sum_marked]
  ring

/-- **The residue is `r lᵀ` over the first**: `-(1/320) J = 𝟙𝟙ᵀ / (𝟙ᵀ (∂_u K) 𝟙)`. -/
theorem residue_eq_div (T : Finset RestEnergy.Turn) (u₀ : ℝ) (D : Matrix Flag Flag ℝ)
    (hD : ∀ x y, HasDerivAt (fun u => law T u 0 x y) (D x y) u₀) :
    -(1 / 320 : ℝ) • (Matrix.of fun _ _ : Flag => (1 : ℝ)) =
      ((fun _ => (1 : ℝ)) ⬝ᵥ (D *ᵥ fun _ => (1 : ℝ)))⁻¹ •
        Matrix.vecMulVec (fun _ : Flag => (1 : ℝ)) (fun _ : Flag => (1 : ℝ)) := by
  rw [ones_dKu_ones T u₀ D hD]
  ext x y
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one]
  norm_num

/-- The residue of the resolvent at its pole is `𝟙𝟙ᵀ / (𝟙ᵀ (∂_u K) 𝟙)`. -/
theorem tendsto_residue_div (T : Finset RestEnergy.Turn) (u₀ : ℝ) (D : Matrix Flag Flag ℝ)
    (hD : ∀ x y, HasDerivAt (fun u => law T u 0 x y) (D x y) u₀) :
    Filter.Tendsto (fun u : ℝ => (u - 1 / 4) • ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹)
      (nhdsWithin (1 / 4) {1 / 4}ᶜ)
      (nhds (((fun _ => (1 : ℝ)) ⬝ᵥ (D *ᵥ fun _ => (1 : ℝ)))⁻¹ •
        Matrix.vecMulVec (fun _ : Flag => (1 : ℝ)) (fun _ : Flag => (1 : ℝ)))) := by
  rw [← residue_eq_div T u₀ D hD]
  exact tendsto_residue

/-- **The shift is minus the second over the first**: `ζ'(0) = -(𝟙ᵀ (∂_j K) 𝟙) / (𝟙ᵀ (∂_u K) 𝟙)`. -/
theorem shift_eq_div (T : Finset RestEnergy.Turn) (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : DifferentiableAt ℝ v 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), weighted T (Real.exp j) *ᵥ v j = lam j • v j)
    (u₀ : ℝ) (D E : Matrix Flag Flag ℝ) (hD : ∀ x y, HasDerivAt (fun u => law T u 0 x y) (D x y) u₀)
    (hE : ∀ x y, HasDerivAt (fun j => law T (1 / 4) j x y) (E x y) 0) :
    deriv (fun j => 1 / lam j) 0 =
      -((fun _ => (1 : ℝ)) ⬝ᵥ (E *ᵥ fun _ => (1 : ℝ))) / ((fun _ => (1 : ℝ)) ⬝ᵥ (D *ᵥ fun _ => (1 : ℝ))) := by
  rw [deriv_zero_eq T lam v hlam hv hlam0 hv0 heig, ones_dKj_ones T E hE, ones_dKu_ones T u₀ D hD]
  ring

/-! ## The shift is the share; the library's shares -/

/-- **The shift is the share**: the rate of the zero is the share of `T` for every share that the exchanges
keep. -/
theorem shift_eq_share (T : Finset RestEnergy.Turn) {f : RestEnergy.Turn → ℝ} (hf : KeptByExchanges f)
    (hsum : ∑ τ, f τ = 1) (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ)
    (hlam : DifferentiableAt ℝ lam 0) (hv : DifferentiableAt ℝ v 0)
    (hlam0 : lam 0 = 4) (hv0 : v 0 = fun _ => 1)
    (heig : ∀ᶠ j in nhds (0 : ℝ), weighted T (Real.exp j) *ᵥ v j = lam j • v j) :
    -(deriv (fun j => 1 / lam j) 0) / (1 / lam 0) = ∑ τ ∈ T, f τ := by
  rw [zero_rate T lam v hlam hv hlam0 hv0 heig, kept_sum_share hf hsum T]

/-- **The share of the transitions that do not start in the reference of a turn**: `296/320`. -/
theorem share_outside {f : RestEnergy.Turn → ℝ} (hf : KeptByExchanges f) (hsum : ∑ τ, f τ = 1)
    (e : RestEnergy.Turn) :
    ∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e), f τ = 296 / 320 := by
  rw [kept_sum_share hf hsum, (Reference.counts_outside e).1]
  norm_num

/-- **The share of those of them that leave along the line of the turn**: `60/320`. -/
theorem share_outsideAlong {f : RestEnergy.Turn → ℝ} (hf : KeptByExchanges f) (hsum : ∑ τ, f τ = 1)
    (e : RestEnergy.Turn) :
    ∑ τ ∈ (Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e)).filter
      (fun τ => τ.1.2 = e.1.2), f τ = 60 / 320 := by
  rw [kept_sum_share hf hsum, (Reference.counts_outside e).2.1]
  norm_num

/-- **The share of the second among the first is the library's `share 2 = 60/296`.** -/
theorem share_two_eq {f : RestEnergy.Turn → ℝ} (hf : KeptByExchanges f) (hsum : ∑ τ, f τ = 1)
    (e : RestEnergy.Turn) :
    (∑ τ ∈ (Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e)).filter
        (fun τ => τ.1.2 = e.1.2), f τ) /
      (∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e), f τ) =
      EndpointWeights.share 2 := by
  rw [share_outsideAlong hf hsum e, share_outside hf hsum e]
  norm_num [EndpointWeights.share]

/-- **The share of the first among itself is the library's `share 3 = 296/296`.** -/
theorem share_three_eq {f : RestEnergy.Turn → ℝ} (hf : KeptByExchanges f) (hsum : ∑ τ, f τ = 1)
    (e : RestEnergy.Turn) :
    (∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e), f τ) /
      (∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e), f τ) =
      EndpointWeights.share 3 := by
  rw [share_outside hf hsum e, EndpointWeights.share_three]
  norm_num

/-- The library's `share 2` is the number of the second over the number of the first, for every turn. -/
theorem share_counts_two (e : RestEnergy.Turn) :
    EndpointWeights.share 2 =
      (((Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e)).filter
        (fun τ => τ.1.2 = e.1.2)).card : ℝ) /
      ((Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e)).card : ℝ) := by
  rw [(Reference.counts_outside e).1, (Reference.counts_outside e).2.1]
  norm_num [EndpointWeights.share]

/-- The library's `share 3` is the number of the first over itself, for every turn. -/
theorem share_counts_three (e : RestEnergy.Turn) :
    EndpointWeights.share 3 =
      ((Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e)).card : ℝ) /
      ((Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e)).card : ℝ) := by
  rw [(Reference.counts_outside e).1, EndpointWeights.share_three]
  norm_num

/-- **The ratio of the two shifts is the library's `share 2`**: the walk weighted on the transitions that do
not start in the reference of a turn and on those of them along its line. -/
theorem shift_ratio_eq_share_two (e : RestEnergy.Turn) (lam₁ lam₂ : ℝ → ℝ) (v₁ v₂ : ℝ → Flag → ℝ)
    (hlam₁ : DifferentiableAt ℝ lam₁ 0) (hv₁ : DifferentiableAt ℝ v₁ 0)
    (hlam₁0 : lam₁ 0 = 4) (hv₁0 : v₁ 0 = fun _ => 1)
    (heig₁ : ∀ᶠ j in nhds (0 : ℝ),
      weighted (Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e))
        (Real.exp j) *ᵥ v₁ j = lam₁ j • v₁ j)
    (hlam₂ : DifferentiableAt ℝ lam₂ 0) (hv₂ : DifferentiableAt ℝ v₂ 0)
    (hlam₂0 : lam₂ 0 = 4) (hv₂0 : v₂ 0 = fun _ => 1)
    (heig₂ : ∀ᶠ j in nhds (0 : ℝ),
      weighted ((Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e)).filter
        (fun τ => τ.1.2 = e.1.2)) (Real.exp j) *ᵥ v₂ j = lam₂ j • v₂ j) :
    (-(deriv (fun j => 1 / lam₂ j) 0) / (1 / lam₂ 0)) / (-(deriv (fun j => 1 / lam₁ j) 0) / (1 / lam₁ 0)) =
      EndpointWeights.share 2 := by
  rw [zero_rate _ lam₁ v₁ hlam₁ hv₁ hlam₁0 hv₁0 heig₁, zero_rate _ lam₂ v₂ hlam₂ hv₂ hlam₂0 hv₂0 heig₂,
    (Reference.counts_outside e).1, (Reference.counts_outside e).2.1]
  norm_num [EndpointWeights.share]

end

end ClosedDescription.Detection
