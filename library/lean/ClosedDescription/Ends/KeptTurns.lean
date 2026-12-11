import Mathlib
import ClosedDescription.Equations.Kernel
import ClosedDescription.History.EarlyEnd
import ClosedDescription.Ends.CommonAnswer
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.History.Recurrence

/-!
# The kept turns of a source, as an elimination of the walk on the turns

The walk on the `320` turns (`RestEnergy.turnWalk`) is a matrix of transfers. For the line `h` the
reference of the source records six arrivals; the `24` turns that start at them are eliminated (`Gone`),
the other `296` are kept (`Kept`). Every turn goes to itself on its side, and the walk is the block matrix
`fromBlocks A B C D`, the kept turns first (`blocks_eq`, `card_gone`).

* Two eliminated turns in succession are never followed by a third: `D D = 0` (`gone_sq`). So `1 - D` is
  invertible with the inverse `1 + D`, and the matrix on the kept turns that the library writes out
  (`EndpointWeights.traced`) is the first return at the count one, `A + B C + B D C`
  (`traced_eq_firstReturn`).
* Every row and every column of the blocks adds up to one (`blocks_sums`). The general theorems then give
  the unit sums of the matrix on the kept turns (`unit_sums_from_kernel`) and the whole count: the sum of
  the entries of the derivative of the first return at the count one is `296 + 24 = 320`, the number of
  all the turns (`count_whole_turns`).
* A kept turn starts at a common outcome other than the outcome of equal answers (`kept_start`); the
  twenty turns that start at that outcome are all eliminated (`card_start_empty`). Hence the cross term of
  a kept turn and a whole closed word vanishes for every word and every continuation `X` with `X 0 = 0`
  (`kept_cross_term`); without `X 0 = 0` it need not vanish (`kept_cross_term_constant`). The control:
  for a turn that starts at the outcome of equal answers, the empty word and the multiplication by the
  line out give the cross term one (`start_empty_overlap`).
* Along the line `h` there are `60` kept turns (`card_along`); `4` of them start at the other end `g h` of
  the edge of `h` at the origin and pass that edge, `56` do not (`card_through`). Their shares among the
  `296`, times `9/250`, are `27/3700` and `63/9250` (`kept_shares`).

Thing: the walk on the `320` turns with the `24` turns of the reference of a source eliminated; a kept
  turn and a whole closed word at the outcome of equal answers.
Unknown: the matrix on the `296` kept turns as an elimination; the cross term of a kept turn and a word.
Uses: `Kernel.firstReturn`, `Kernel.nilpotent`, `Kernel.reduced_row_sum`, `Kernel.reduced_col_sum`,
  `Kernel.count_whole`; `EarlyEnd.cross_term`, `EarlyEnd.cross_term_constant`; `CommonAnswer.shares`; `RestEnergy.turnWalk`,
  `RestEnergy.turnWalk_row_sum`, `RestEnergy.turnWalk_col_sum`; `EndpointWeights.traced`,
  `EndpointWeights.BOO_point`; `Recurrence.Retained`, `Recurrence.retainedTurns_counts`.
Gives: `blocks_eq`, `gone_sq`, `traced_eq_firstReturn`, `unit_sums_from_kernel`, `count_whole_turns`,
  `kept_start`, `kept_cross_term`, `card_through`, `kept_shares`.
-/

namespace ClosedDescription.KeptTurns

open scoped Matrix

/-! ## The two sides of the turns and the four blocks of the walk -/

/-- The kept turns of the line `h`: those that start outside the six arrivals of the reference. -/
abbrev Kept (h : Fin 5) : Type := EndpointWeights.Retained h

/-- The eliminated turns of the line `h`: those that start at one of the six arrivals of the reference. -/
abbrev Gone (h : Fin 5) : Type := {τ : RestEnergy.Turn // τ.1.1 ∈ RestEnergy.sourceArrivals h}

/-- The walk from a kept turn to a kept turn. -/
def blockA (h : Fin 5) : Matrix (Kept h) (Kept h) ℚ := fun β α => RestEnergy.turnWalk β.1 α.1

/-- The walk from an eliminated turn to a kept turn. -/
def blockB (h : Fin 5) : Matrix (Kept h) (Gone h) ℚ := fun β γ => RestEnergy.turnWalk β.1 γ.1

/-- The walk from a kept turn to an eliminated turn. -/
def blockC (h : Fin 5) : Matrix (Gone h) (Kept h) ℚ := fun γ α => RestEnergy.turnWalk γ.1 α.1

/-- The walk from an eliminated turn to an eliminated turn. -/
def blockD (h : Fin 5) : Matrix (Gone h) (Gone h) ℚ := fun γ δ => RestEnergy.turnWalk γ.1 δ.1

/-- Every turn is kept or eliminated, and goes to itself on its side. -/
def sides (h : Fin 5) : RestEnergy.Turn ≃ Kept h ⊕ Gone h where
  toFun τ := if hτ : τ.1.1 ∈ RestEnergy.sourceArrivals h then Sum.inr ⟨τ, hτ⟩ else Sum.inl ⟨τ, hτ⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv τ := by
    by_cases hτ : τ.1.1 ∈ RestEnergy.sourceArrivals h <;> simp [hτ]
  right_inv x := by
    rcases x with β | γ
    · simp [β.2]
    · simp [γ.2]

theorem sides_symm_inl (h : Fin 5) (β : Kept h) : (sides h).symm (Sum.inl β) = β.1 := rfl

theorem sides_symm_inr (h : Fin 5) (γ : Gone h) : (sides h).symm (Sum.inr γ) = γ.1 := rfl

/-- A kept turn goes to itself on the kept side. -/
theorem sides_kept (h : Fin 5) (β : Kept h) : sides h β.1 = Sum.inl β :=
  (sides h).apply_symm_apply (Sum.inl β)

/-- An eliminated turn goes to itself on the eliminated side. -/
theorem sides_gone (h : Fin 5) (γ : Gone h) : sides h γ.1 = Sum.inr γ :=
  (sides h).apply_symm_apply (Sum.inr γ)

/-- There are `296` kept turns. -/
theorem card_kept (h : Fin 5) : Fintype.card (Kept h) = 296 :=
  EndpointWeights.card_retained h

/-- **There are `24` eliminated turns**: `320 = 296 + 24`. -/
theorem card_gone (h : Fin 5) : Fintype.card (Gone h) = 24 := by
  have e := Fintype.card_congr (sides h)
  rw [Fintype.card_sum, RestEnergy.card_turn, card_kept] at e
  omega

/-- In blocks, the walk on the turns: the kept turns first, the eliminated turns second. -/
theorem fromBlocks_eq_reindex (h : Fin 5) :
    Matrix.fromBlocks (blockA h) (blockB h) (blockC h) (blockD h) =
      Matrix.reindex (sides h) (sides h) RestEnergy.turnWalk := by
  ext (β | γ) (α | δ) <;> rfl

/-- **The walk in blocks.** There is an equivalence of the turns with the kept and the eliminated turns,
each turn going to itself on its side, under which the walk is `fromBlocks A B C D`. -/
theorem blocks_eq (h : Fin 5) :
    ∃ e : RestEnergy.Turn ≃ Kept h ⊕ Gone h,
      (∀ β : Kept h, e β.1 = Sum.inl β) ∧ (∀ γ : Gone h, e γ.1 = Sum.inr γ) ∧
        Matrix.fromBlocks (blockA h) (blockB h) (blockC h) (blockD h) =
          Matrix.reindex e e RestEnergy.turnWalk :=
  ⟨sides h, sides_kept h, sides_gone h, fromBlocks_eq_reindex h⟩

/-! ## Two eliminated turns in succession -/

/-- **`D D = 0`**: an eliminated turn is followed by at most one eliminated turn. -/
theorem gone_sq (h : Fin 5) : blockD h * blockD h = 0 := by
  ext γ δ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ε _ => ?_
  have hγ : EndpointWeights.inO h γ.1 = 1 := by simp [EndpointWeights.inO, γ.2]
  have hε : EndpointWeights.inO h ε.1 = 1 := by simp [EndpointWeights.inO, ε.2]
  have hδ : EndpointWeights.inO h δ.1 = 1 := by simp [EndpointWeights.inO, δ.2]
  have key := EndpointWeights.BOO_point h γ.1 ε.1 δ.1
  simp only [hγ, hε, hδ, one_mul, mul_one] at key
  exact key

/-- `1 - D` is invertible, with the inverse `1 + D`. -/
theorem unit_gone (h : Fin 5) : IsUnit (1 - blockD h) :=
  (Kernel.nilpotent (blockA h) (blockB h) (blockC h) (blockD h) (gone_sq h)).1

/-! ## The matrix on the kept turns is the first return at the count one -/

/-- `D_M` is diagonal, with `1` on the kept turns and `0` on the eliminated ones. -/
theorem DM_eq_diagonal (h : Fin 5) :
    EndpointWeights.DM h = Matrix.diagonal fun τ => 1 - EndpointWeights.inO h τ := by
  ext β α
  rw [EndpointWeights.DM, EndpointWeights.DO, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs <;> simp

/-- A sum over the turns with the indicator of the eliminated turns is a sum over the eliminated turns. -/
theorem sum_inO_mid (h : Fin 5) (f g : RestEnergy.Turn → ℚ) :
    ∑ τ, f τ * EndpointWeights.inO h τ * g τ = ∑ γ : Gone h, f γ.1 * g γ.1 := by
  rw [← Finset.sum_subtype
      (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ RestEnergy.sourceArrivals h)
      (fun τ => by simp) (fun τ => f τ * g τ), Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : τ.1.1 ∈ RestEnergy.sourceArrivals h
  · simp [EndpointWeights.inO, hτ]
  · simp [EndpointWeights.inO, hτ]

/-- A step through an eliminated turn: `(M D_O P) β α = Σ_{γ eliminated} M β γ P γ α`. -/
theorem walk_DO_apply (h : Fin 5) (M : Matrix RestEnergy.Turn RestEnergy.Turn ℚ)
    (β α : RestEnergy.Turn) :
    (M * EndpointWeights.DO h * RestEnergy.turnWalk) β α =
      ∑ γ : Gone h, M β γ.1 * RestEnergy.turnWalk γ.1 α := by
  rw [Matrix.mul_apply]
  simp only [EndpointWeights.DO, Matrix.mul_diagonal]
  exact sum_inO_mid h (fun γ => M β γ) (fun γ => RestEnergy.turnWalk γ α)

/-- The entries of the walk through the eliminated turns, `P + P D_O P + P D_O P D_O P`. -/
theorem Xmat_apply (h : Fin 5) (β α : RestEnergy.Turn) :
    EndpointWeights.Xmat h β α = RestEnergy.turnWalk β α +
      ∑ γ : Gone h, RestEnergy.turnWalk β γ.1 * RestEnergy.turnWalk γ.1 α +
      ∑ δ : Gone h, (∑ γ : Gone h, RestEnergy.turnWalk β γ.1 * RestEnergy.turnWalk γ.1 δ.1) *
        RestEnergy.turnWalk δ.1 α := by
  simp only [EndpointWeights.Xmat, Matrix.add_apply, walk_DO_apply]

/-- On the kept turns the two projections of `D_M X D_M` act as one. -/
theorem traced_apply (h : Fin 5) (β α : Kept h) :
    EndpointWeights.traced h β α = EndpointWeights.Xmat h β.1 α.1 := by
  have hβ : EndpointWeights.inO h β.1 = 0 := by simp [EndpointWeights.inO, β.2]
  have hα : EndpointWeights.inO h α.1 = 0 := by simp [EndpointWeights.inO, α.2]
  show (EndpointWeights.DM h * EndpointWeights.Xmat h * EndpointWeights.DM h) β.1 α.1 = _
  simp only [DM_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, hβ, hα, sub_zero, one_mul,
    mul_one]

/-- The matrix on the kept turns, in blocks: `A + B C + B D C`. -/
theorem traced_eq_sum (h : Fin 5) :
    EndpointWeights.traced h = blockA h + blockB h * blockC h + blockB h * blockD h * blockC h := by
  ext β α
  rw [traced_apply, Xmat_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, blockA, blockB, blockC, blockD]

/-- **The `296` are the elimination of the `24`**: the matrix on the kept turns is the first return at
the count one, and, the eliminated block being nilpotent, it is `A + B C + B D C`. -/
theorem traced_eq_firstReturn (h : Fin 5) :
    EndpointWeights.traced h = Kernel.firstReturn (blockA h) (blockB h) (blockC h) (blockD h) 1 ∧
      Kernel.firstReturn (blockA h) (blockB h) (blockC h) (blockD h) 1 =
        blockA h + blockB h * blockC h + blockB h * blockD h * blockC h := by
  have hN := (Kernel.nilpotent (blockA h) (blockB h) (blockC h) (blockD h) (gone_sq h)).2.2
  exact ⟨(traced_eq_sum h).trans hN.symm, hN⟩

/-! ## Unit sums and the whole count, from the general theorems -/

/-- **Every row and every column of the blocks adds up to one.** -/
theorem blocks_sums (h : Fin 5) :
    (∀ i, ∑ j, Matrix.fromBlocks (blockA h) (blockB h) (blockC h) (blockD h) i j = 1) ∧
      ∀ j, ∑ i, Matrix.fromBlocks (blockA h) (blockB h) (blockC h) (blockD h) i j = 1 := by
  rw [fromBlocks_eq_reindex]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp (sides h).symm fun τ => RestEnergy.turnWalk ((sides h).symm i) τ).trans
      (RestEnergy.turnWalk_row_sum _)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp (sides h).symm fun τ => RestEnergy.turnWalk τ ((sides h).symm j)).trans
      (RestEnergy.turnWalk_col_sum _)

/-- **The unit sums of the matrix on the kept turns, from the general theorems** `Kernel.reduced_row_sum`
and `Kernel.reduced_col_sum`. -/
theorem unit_sums_from_kernel (h : Fin 5) :
    (∀ i, ∑ j, EndpointWeights.traced h i j = 1) ∧ ∀ j, ∑ i, EndpointWeights.traced h i j = 1 := by
  rw [(traced_eq_firstReturn h).1]
  exact ⟨Kernel.reduced_row_sum _ _ _ _ (blocks_sums h).1 (unit_gone h),
    Kernel.reduced_col_sum _ _ _ _ (blocks_sums h).2 (unit_gone h)⟩

/-- **The whole count**: counted in kept turns, a whole return has the length of all the turns,
`296 + 24 = 320`. -/
theorem count_whole_turns (h : Fin 5) :
    ∑ i, ∑ j, Kernel.firstReturnDeriv (blockA h) (blockB h) (blockC h) (blockD h) i j = 320 := by
  rw [Kernel.count_whole _ _ _ _ (blocks_sums h).1 (blocks_sums h).2 (unit_gone h), card_kept,
    card_gone]
  norm_num

/-- The same count is the number of all the turns. -/
theorem count_whole_eq_card_turn (h : Fin 5) :
    ∑ i, ∑ j, Kernel.firstReturnDeriv (blockA h) (blockB h) (blockC h) (blockD h) i j =
      Fintype.card RestEnergy.Turn := by
  rw [count_whole_turns, RestEnergy.card_turn]
  norm_num

/-! ## A kept turn does not start at the outcome of equal answers -/

/-- The kept turns as a predicate are the kept turns of the elimination. -/
theorem retained_iff (h : Fin 5) (τ : RestEnergy.Turn) :
    Recurrence.Retained h τ ↔ τ.1.1 ∉ RestEnergy.sourceArrivals h := by
  rw [EndpointWeights.mem_sourceArrivals]
  exact Iff.rfl

/-- **A kept turn starts at a common outcome other than the outcome of equal answers.** -/
theorem kept_start (h : Fin 5) (τ : RestEnergy.Turn) (hτ : Recurrence.Retained h τ) :
    τ.1.1.1.1 ≠ ∅ ∧ Even τ.1.1.1.1.card := by
  unfold Recurrence.Retained at hτ
  exact ⟨fun h0 => hτ (Or.inl h0), τ.1.1.1.2⟩

/-- Twenty turns start at the outcome of equal answers: five arrivals, four departures each. -/
theorem card_start_empty_count :
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1.1.1 = ∅).card = 20 := by
  decide +kernel

/-- **The twenty turns that start at the outcome of equal answers**: none of them is kept; all of them are
among the `24` eliminated turns. -/
theorem card_start_empty (h : Fin 5) :
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1.1.1 = ∅).card = 20 ∧
      ∀ τ : RestEnergy.Turn, τ.1.1.1.1 = ∅ →
        ¬ Recurrence.Retained h τ ∧ τ.1.1 ∈ RestEnergy.sourceArrivals h :=
  ⟨card_start_empty_count, fun τ h0 =>
    ⟨fun hk => (kept_start h τ hk).1 h0, (EndpointWeights.mem_sourceArrivals h τ.1.1).2 (Or.inl h0)⟩⟩

/-- **The cross term of a kept turn and a whole closed word vanishes**, for every word and every
continuation `X` with `X 0 = 0`: the turn is kept with the outcome at which it starts, which is not the
outcome of equal answers. -/
theorem kept_cross_term {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hJ : IsPairing J) (hγ : IsFrame J γ) (h : Fin 5) (τ : RestEnergy.Turn)
    (hτ : Recurrence.Retained h τ) (w : List (Fin 5))
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (hX : X 0 = 0) :
    ∑ S' ∈ EarlyEnd.evenSets,
      EarlyEnd.inner (EarlyEnd.turnOp J γ τ.1.2 τ.1.1.1.1 (Markings.ketS J γ S'))
        (X (EarlyEnd.wordOp J γ w (Markings.ketS J γ S'))) = 0 :=
  (EarlyEnd.cross_term hJ hγ (kept_start h τ hτ).2 (kept_start h τ hτ).1 τ.1.2 w X hX).2.1

/-- The same in the other order. -/
theorem kept_cross_term_swap {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hJ : IsPairing J) (hγ : IsFrame J γ) (h : Fin 5) (τ : RestEnergy.Turn)
    (hτ : Recurrence.Retained h τ) (w : List (Fin 5))
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (hX : X 0 = 0) :
    ∑ S' ∈ EarlyEnd.evenSets,
      EarlyEnd.inner (EarlyEnd.wordOp J γ w (Markings.ketS J γ S'))
        (X (EarlyEnd.turnOp J γ τ.1.2 τ.1.1.1.1 (Markings.ketS J γ S'))) = 0 :=
  (EarlyEnd.cross_term hJ hγ (kept_start h τ hτ).2 (kept_start h τ hτ).1 τ.1.2 w X hX).2.2

/-- Without `X 0 = 0` the cross term of a kept turn need not vanish: the constant map with the value
`γ_s |S⟩`, which is not zero, gives one for every word. -/
theorem kept_cross_term_constant {J : Matrix (Fin 4) (Fin 4) ℂ}
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) (hγ : IsFrame J γ) (h : Fin 5)
    (τ : RestEnergy.Turn) (hτ : Recurrence.Retained h τ) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ, X 0 ≠ 0 ∧ ∀ w : List (Fin 5),
      ∑ S' ∈ EarlyEnd.evenSets,
        EarlyEnd.inner (EarlyEnd.turnOp J γ τ.1.2 τ.1.1.1.1 (Markings.ketS J γ S'))
          (X (EarlyEnd.wordOp J γ w (Markings.ketS J γ S'))) = 1 := by
  have hS := (kept_start h τ hτ).2
  refine ⟨fun _ => γ τ.1.2 * Markings.ketS J γ τ.1.1.1.1, ?_, fun w => ?_⟩
  · intro h0
    have h1 := EarlyEnd.inner_ketS_self hJ hγ τ.1.1.1.1
    rw [← EarlyEnd.inner_gamma_mul hγ τ.1.2,
      show γ τ.1.2 * Markings.ketS J γ τ.1.1.1.1 = 0 from h0, EarlyEnd.inner_zero_left] at h1
    exact zero_ne_one h1
  · exact EarlyEnd.cross_term_constant hJ hγ hS τ.1.2

/-- The multiplication on the left by a matrix, as a linear map of the vectors of the pair. -/
def leftMul (G : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun C := G * C
  map_add' C C' := Matrix.mul_add G C C'
  map_smul' a C := Matrix.mul_smul G a C

theorem leftMul_apply (G C : Matrix (Fin 4) (Fin 4) ℂ) : leftMul G C = G * C := rfl

/-- **The control**: for a turn that starts at the outcome of equal answers, the empty word and the
multiplication by the line out (a linear map) give the cross term one, so the cross term does not vanish
for every word and every linear continuation. -/
theorem start_empty_overlap {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hJ : IsPairing J) (hγ : IsFrame J γ) (τ : RestEnergy.Turn) (hτ : τ.1.1.1.1 = ∅) :
    ∑ S' ∈ EarlyEnd.evenSets,
        EarlyEnd.inner (EarlyEnd.turnOp J γ τ.1.2 τ.1.1.1.1 (Markings.ketS J γ S'))
          (leftMul (γ τ.1.2) (EarlyEnd.wordOp J γ [] (Markings.ketS J γ S'))) = 1 ∧
      ∃ (w : List (Fin 5)) (X : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ),
        ∑ S' ∈ EarlyEnd.evenSets,
          EarlyEnd.inner (EarlyEnd.turnOp J γ τ.1.2 τ.1.1.1.1 (Markings.ketS J γ S'))
            (X (EarlyEnd.wordOp J γ w (Markings.ketS J γ S'))) ≠ 0 := by
  have h1 : ∑ S' ∈ EarlyEnd.evenSets,
      EarlyEnd.inner (EarlyEnd.turnOp J γ τ.1.2 τ.1.1.1.1 (Markings.ketS J γ S'))
        (leftMul (γ τ.1.2) (EarlyEnd.wordOp J γ [] (Markings.ketS J γ S'))) = 1 := by
    rw [hτ, Finset.sum_eq_single (∅ : Finset (Fin 5))]
    · rw [EarlyEnd.turnOp_ketS hJ hγ EarlyEnd.even_card_empty EarlyEnd.even_card_empty,
        ite_eq_left rfl, EarlyEnd.wordOp_ketS hJ hγ EarlyEnd.even_card_empty, ite_eq_left rfl,
        List.reverse_nil, EarlyEnd.gprod_nil, one_mul, leftMul_apply, EarlyEnd.inner_gamma_mul hγ,
        EarlyEnd.inner_ketS_self hJ hγ]
    · intro S' hS' hne
      rw [EarlyEnd.turnOp_ketS hJ hγ EarlyEnd.even_card_empty (EarlyEnd.mem_evenSets.1 hS'),
        ite_eq_right (Ne.symm hne), EarlyEnd.inner_zero_left]
    · intro h0
      exact absurd (EarlyEnd.mem_evenSets.2 EarlyEnd.even_card_empty) h0
  exact ⟨h1, [], leftMul (γ τ.1.2), fun h0 => one_ne_zero (h1.symm.trans h0)⟩

/-! ## The kept turns along the line of the source -/

/-- **`60` kept turns along `h`.** -/
theorem card_along (h : Fin 5) :
    ((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).card = 60 :=
  (Recurrence.retainedTurns_counts h).2.1

/-- A turn passes the edge between the origin and the outcome `g h` when it leaves one end of that edge
for the other. -/
def PassesEdge (h : Fin 5) (τ : RestEnergy.Turn) : Prop :=
  (τ.1.1.1.1 = ∅ ∧ τ.target.1.1 = Problem.Graph.g h) ∨
    (τ.1.1.1.1 = Problem.Graph.g h ∧ τ.target.1.1 = ∅)

instance decidablePassesEdge (h : Fin 5) : DecidablePred (PassesEdge h) := fun τ =>
  inferInstanceAs (Decidable ((τ.1.1.1.1 = ∅ ∧ τ.target.1.1 = Problem.Graph.g h) ∨
    (τ.1.1.1.1 = Problem.Graph.g h ∧ τ.target.1.1 = ∅)))

theorem card_through_all : ∀ h : Fin 5,
    (((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).filter
        fun τ => τ.1.1.1.1 = Problem.Graph.g h).card = 4 ∧
      (((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).filter
        fun τ => ¬ PassesEdge h τ).card = 56 ∧
      ∀ τ ∈ (Recurrence.retainedTurns h).filter (fun τ => τ.1.2 = h),
        (PassesEdge h τ ↔ τ.1.1.1.1 = Problem.Graph.g h) := by
  decide +kernel

/-- **Of the `60` kept turns along `h`, `4` start at the other end `g h` of the line `h` from the origin;
they are the ones that pass the edge between the origin and `g h`, and `56` do not pass it.** -/
theorem card_through (h : Fin 5) :
    (((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).filter
        fun τ => τ.1.1.1.1 = Problem.Graph.g h).card = 4 ∧
      (((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).filter
        fun τ => ¬ PassesEdge h τ).card = 56 ∧
      ∀ τ ∈ (Recurrence.retainedTurns h).filter (fun τ => τ.1.2 = h),
        (PassesEdge h τ ↔ τ.1.1.1.1 = Problem.Graph.g h) :=
  card_through_all h

/-- **The shares of the two sets among the `296` kept turns, times `9/250`**: `27/3700` for the `60`
along `h` and `63/9250` for the `56` that do not pass the edge. -/
theorem kept_shares (h : Fin 5) :
    ((((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).card : ℚ) /
        (Recurrence.retainedTurns h).card) * (9 / 250) = 27 / 3700 ∧
      (((((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).filter
          fun τ => ¬ PassesEdge h τ).card : ℚ) / (Recurrence.retainedTurns h).card) * (9 / 250) =
        63 / 9250 := by
  rw [card_along h, (card_through h).2.1, Recurrence.card_retainedTurns h]
  exact_mod_cast CommonAnswer.shares

end ClosedDescription.KeptTurns
