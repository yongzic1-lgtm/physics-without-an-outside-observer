import Mathlib
import Problem.Graph
import Problem.Fixed
import Problem.Tables
import ClosedDescription.Equations.Kernel
import ClosedDescription.Equations.OneDenominator

/-!
# The junction and the matrix of the turns

The sixteen joint outcomes are the vertices `Vtx` of `Problem.Graph`, with five lines at each. An arrival is
an outcome with the line by which it was reached (`Flag`, eighty of them); a turn is an arrival followed by a
departure along another line (`Turn`; `card_turn`: `320`), and it leads to the arrival at the other end of its
line of departure (`Turn.target`).

At a junction of the five lines the amplitude with which a line follows a line is the reflection
`(2/5) 𝐉 - 1` (`junctionFive`, the form of `Step.junction_eq` on the five lines): `2/5` to each other line and
`-3/5` on the line itself (`junctionFive_apply`). Given a change of line, the probability of a line is its
squared modulus over the sum of the squared moduli on the other lines: one over the number of the other lines,
the same for each of them (`changeProb`).

The matrix of the turns takes a turn to each turn that starts where it leads, with that probability
(`turnWalk`; its entry is `1/4`, `turnWalk_apply`). Solved as a whole:

* its columns and its rows add up to one (`turnWalk_col_sum`, `turnWalk_row_sum`);
* a vector that it leaves unchanged is constant (`turnWalk_fixed_const`), so a distribution that it leaves
  unchanged gives every turn one over the number of the turns, `1/320` (`stationary_turns`,
  `stationary_turns_value`);
* the equations of first passage to a turn have the one solution `1`: every turn occurs once in the mean
  between two occurrences of a given turn (`mean_visits_eq_one`);
* read in the complex numbers (`turnWalkC`), its unit root is simple, with the right vector `𝟙/320` and the
  left vector `𝟙` (`simpleRoot`): `1 - T + 𝟙𝟙ᵀ/320` is invertible because the fixed vectors are constant
  (`isUnit_of_fixed_const`, for every rational matrix whose columns add up to one).

Thing: the sixteen joint outcomes with their five lines (`Problem.Graph`), their arrivals and turns; the junction solved in `Step` (`Step.junction_eq`), on the five lines.
Unknown: the probability with which a turn follows a turn, and what the matrix of the turns leaves fixed.
Uses: `Problem.Graph` (`Flag`, `step`, `g`, `B`, `row_sums`, `vEmpty`); `Problem.Fixed.P7d_fixed_vectors`; `Problem.Tables.ones`; `Kernel.kernel`; `OneDenominator` (`SimpleRoot`, `simpleRoot_unitSums`).
Gives: `Turn`, `Turn.target`, `card_turn`, `otherLines`, `card_otherLines`, `junctionFive_apply`, `changeProb`, `turnWalk`, `turnWalk_apply`, `turnWalk_col_sum`, `turnWalk_row_sum`, `turnWalk_fixed_const`, `stationary_turns`, `mean_visits_eq_one`, `turnWalkC`, `simpleRoot`.
-/

namespace ClosedDescription.TurnWalk

open Problem.Graph Finset

/-! ## The turns -/

/-- A turn: an arrival followed by a departure along a line other than the line of arrival. -/
abbrev Turn : Type := {q : Flag × Fin 5 // q.2 ≠ q.1.2}

/-- There are `80 × 4 = 320` turns. -/
theorem card_turn : Fintype.card Turn = 320 := by
  decide +kernel

/-- The arrival to which a turn leads. -/
def Turn.target (τ : Turn) : Flag := (step τ.1.1.1 τ.1.2, τ.1.2)

instance instNonemptyTurn : Nonempty Turn := ⟨⟨((vEmpty, 0), 1), by decide⟩⟩

/-- The lines other than the line `t`. -/
def otherLines (t : Fin 5) : Finset (Fin 5) := Finset.univ.filter fun s => s ≠ t

theorem mem_otherLines {s t : Fin 5} : s ∈ otherLines t ↔ s ≠ t := by
  simp [otherLines]

/-- Every line has four other lines. -/
theorem card_otherLines : ∀ t, (otherLines t).card = 4 := by
  decide +kernel

/-! ## The junction on the five lines -/

/-- The junction on the five lines, in the form of `Step.junction_eq`: two over the number of the lines to
each line, less one on the line itself. -/
noncomputable def junctionFive : Matrix (Fin 5) (Fin 5) ℂ :=
  (2 / ((Finset.univ : Finset (Fin 5)).card : ℂ)) • Problem.Tables.ones 5 ℂ - 1

/-- The entries of the junction: `2/5` to another line, `2/5 - 1 = -3/5` on the line itself. -/
theorem junctionFive_apply (j t : Fin 5) :
    junctionFive j t = if j = t then -3 / 5 else 2 / 5 := by
  simp only [junctionFive, Matrix.sub_apply, Matrix.smul_apply, Problem.Tables.ones, Matrix.one_apply,
    smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  split_ifs <;> norm_num

/-- The squared modulus from a line to another line: `4/25`. -/
theorem normSq_junctionFive_ne {a t : Fin 5} (h : a ≠ t) :
    Complex.normSq (junctionFive a t) = 4 / 25 := by
  rw [junctionFive_apply, ite_eq_right h]
  have e : (2 / 5 : ℂ) = ((2 / 5 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.normSq_ofReal]
  norm_num

/-- **Given a change of line, each other line has the same probability**: its squared modulus over the sum
of the squared moduli on the other lines is one over the number of the other lines. -/
theorem changeProb (j t : Fin 5) (hjt : j ≠ t) :
    Complex.normSq (junctionFive j t) / ∑ a ∈ otherLines t, Complex.normSq (junctionFive a t) =
      ((otherLines t).card : ℝ)⁻¹ := by
  have hsum : ∑ a ∈ otherLines t, Complex.normSq (junctionFive a t) =
      ((otherLines t).card : ℝ) * (4 / 25) := by
    calc ∑ a ∈ otherLines t, Complex.normSq (junctionFive a t)
        = ∑ _a ∈ otherLines t, (4 / 25 : ℝ) :=
          Finset.sum_congr rfl fun a ha => normSq_junctionFive_ne (mem_otherLines.1 ha)
      _ = ((otherLines t).card : ℝ) * (4 / 25) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, normSq_junctionFive_ne hjt, card_otherLines]
  norm_num

/-! ## The matrix of the turns -/

/-- **The matrix of the turns.** The entry `turnWalk τ' τ` is the probability of the turn `τ'` after the
turn `τ`: `τ'` starts at the arrival to which `τ` leads and leaves by one of the lines other than the line
`τ.1.2` by which that arrival was reached, each with one over the number of those lines. -/
def turnWalk : Matrix Turn Turn ℚ :=
  Matrix.of fun τ' τ => if τ'.1.1 = τ.target then ((otherLines τ.1.2).card : ℚ)⁻¹ else 0

/-- The entry of the matrix of the turns: `1/4` on every turn that starts where the turn leads. -/
theorem turnWalk_apply (τ' τ : Turn) :
    turnWalk τ' τ = if τ'.1.1 = τ.target then 1 / 4 else 0 := by
  simp only [turnWalk, Matrix.of_apply, card_otherLines]
  split_ifs <;> norm_num

/-- An entry of a matrix applied to a vector. -/
theorem mulVec_apply_eq {n : Type*} [Fintype n] (M : Matrix n n ℚ) (v : n → ℚ) (i : n) :
    M.mulVec v i = ∑ j, M i j * v j := rfl

/-- A sum over the turns, as a sum over the arrivals and the departures along the other lines. -/
theorem sum_turn {M : Type*} [AddCommMonoid M] (F : Flag → Fin 5 → M) :
    ∑ τ : Turn, F τ.1.1 τ.1.2 = ∑ x : Flag, ∑ s : Fin 5, if s ≠ x.2 then F x s else 0 := by
  rw [← Finset.sum_subtype (p := fun q : Flag × Fin 5 => q.2 ≠ q.1.2)
      (univ.filter fun q : Flag × Fin 5 => q.2 ≠ q.1.2) (fun q => by simp) (fun q => F q.1 q.2),
    Finset.sum_filter, Fintype.sum_prod_type]

/-- Four departures from every arrival. -/
theorem sum_ne_const (t : Fin 5) (c : ℚ) : (∑ s : Fin 5, if s ≠ t then c else 0) = 4 * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h : ∀ t : Fin 5, (univ.filter fun s : Fin 5 => s ≠ t).card = 4 := by decide +kernel
  rw [h t]
  norm_num

/-- Among the departures from the arrival `y`, the one that leads to the arrival `x` is counted by
`B x y`. -/
theorem sum_dep_target (x y : Flag) (c : ℚ) :
    (∑ s : Fin 5, if s ≠ y.2 then (if x = (step y.1 s, s) then c else 0) else 0) =
      (B x y : ℚ) * c := by
  rw [Fintype.sum_eq_single x.2]
  · by_cases h1 : x.2 = y.2
    · have hB : B x y = 0 := by simp [B, h1]
      rw [hB, ite_eq_right (not_not.2 h1)]
      simp
    · by_cases h2 : x.1.1 = symmDiff y.1.1 (g x.2)
      · have hx : x = (step y.1 x.2, x.2) := Prod.ext (Subtype.ext h2) rfl
        have hB : B x y = 1 := by simp [B, h1, h2]
        rw [hB, ite_eq_left h1, ite_eq_left hx]
        simp
      · have hx : x ≠ (step y.1 x.2, x.2) := fun h => h2 (congrArg (fun z : Flag => z.1.1) h)
        have hB : B x y = 0 := by simp [B, h2]
        rw [hB, ite_eq_left h1, ite_eq_right hx]
        simp
  · intro s hs
    have hx : x ≠ (step y.1 s, s) := fun h => hs (congrArg Prod.snd h).symm
    rw [ite_eq_right hx]
    simp

/-- The turns that lead to the arrival `x`, weighted by a function of the arrival at which they start,
add up to the `B`-weighted sum over the arrivals. -/
theorem sum_turns_to (x : Flag) (φ : Flag → ℚ) :
    ∑ τ : Turn, (if x = τ.target then φ τ.1.1 else 0) = ∑ y : Flag, (B x y : ℚ) * φ y := by
  show ∑ τ : Turn, (if x = (step τ.1.1.1 τ.1.2, τ.1.2) then φ τ.1.1 else 0) = _
  rw [sum_turn (fun y s => if x = (step y.1 s, s) then φ y else 0)]
  exact Finset.sum_congr rfl fun y _ => sum_dep_target x y (φ y)

/-- **The columns add up to one.** -/
theorem turnWalk_col_sum (τ : Turn) : ∑ τ', turnWalk τ' τ = 1 := by
  simp only [turnWalk_apply]
  rw [sum_turn (fun y _ => if y = τ.target then (1 / 4 : ℚ) else 0),
    Fintype.sum_eq_single τ.target]
  · rw [ite_eq_left rfl, sum_ne_const]
    norm_num
  · intro y hy
    rw [ite_eq_right hy]
    simp

/-- **The rows add up to one.** -/
theorem turnWalk_row_sum (τ' : Turn) : ∑ τ, turnWalk τ' τ = 1 := by
  simp only [turnWalk_apply]
  rw [sum_turns_to τ'.1.1 (fun _ => (1 / 4 : ℚ)), ← Finset.sum_mul]
  have hrow : ∑ y, (B τ'.1.1 y : ℚ) = 4 := by
    rw [← Nat.cast_sum, row_sums]
    norm_num
  rw [hrow]
  norm_num

/-! ## What the matrix of the turns leaves fixed -/

/-- The value at an arrival of a vector on the turns: one over the number of the lines other than the line
of the arrival, times its sum over the turns that lead there. -/
def arrivalValue (w : Turn → ℚ) (x : Flag) : ℚ :=
  ((otherLines x.2).card : ℚ)⁻¹ * ∑ τ : Turn, (if x = τ.target then w τ else 0)

theorem arrivalValue_eq (w : Turn → ℚ) (x : Flag) :
    arrivalValue w x = (1 / 4) * ∑ τ : Turn, (if x = τ.target then w τ else 0) := by
  rw [arrivalValue, card_otherLines]
  norm_num

/-- **A vector that the matrix of the turns leaves unchanged is constant.** -/
theorem turnWalk_fixed_const (w : Turn → ℚ) (hw : turnWalk.mulVec w = w) :
    ∃ c : ℚ, ∀ τ, w τ = c := by
  -- the value at a turn is the value at the arrival at which it starts
  have hwφ : ∀ τ', w τ' = arrivalValue w τ'.1.1 := by
    intro τ'
    rw [← congrFun hw τ', mulVec_apply_eq, arrivalValue_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [turnWalk_apply]
    split_ifs <;> ring
  -- on the arrivals it is fixed by `B / 4`
  have hφB : ∀ x, arrivalValue w x = (1 / 4) * ∑ y, (B x y : ℚ) * arrivalValue w y := by
    intro x
    have hs : ∑ τ : Turn, (if x = τ.target then w τ else 0) =
        ∑ τ : Turn, (if x = τ.target then arrivalValue w τ.1.1 else 0) := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hwφ τ]
    rw [← sum_turns_to x (arrivalValue w), arrivalValue_eq, hs]
  -- shifted by a constant it is positive, and `Problem.Fixed.P7d_fixed_vectors` applies
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ (arrivalValue w)
    ⟨((vEmpty, 0) : Flag), Finset.mem_univ _⟩
  obtain ⟨C, hpos⟩ : ∃ C : ℚ, ∀ x, 0 < arrivalValue w x + C :=
    ⟨1 - arrivalValue w x0, fun x => by have := hx0 x (Finset.mem_univ x); linarith⟩
  have hψeq : ∀ x, ((arrivalValue w x + C : ℚ) : ℝ) =
      (1 / 4) * ∑ y, (B x y : ℝ) * ((arrivalValue w y + C : ℚ) : ℝ) := by
    intro x
    have hrow : ∑ y, (B x y : ℚ) = 4 := by
      rw [← Nat.cast_sum, row_sums x]
      norm_num
    have h1 : arrivalValue w x + C = (1 / 4) * ∑ y, (B x y : ℚ) * (arrivalValue w y + C) := by
      have e : ∑ y, (B x y : ℚ) * (arrivalValue w y + C) =
          ∑ y, (B x y : ℚ) * arrivalValue w y + (∑ y, (B x y : ℚ)) * C := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [e, hrow]
      conv_lhs => rw [hφB x]
      ring
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) h1
    push_cast at h2 ⊢
    linarith
  have hne : (fun x => ((arrivalValue w x + C : ℚ) : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h (vEmpty, 0)
    simp only [Pi.zero_apply] at h0
    have h0' : arrivalValue w (vEmpty, 0) + C = 0 := by exact_mod_cast h0
    have := hpos (vEmpty, 0)
    linarith
  obtain ⟨-, c, hc⟩ := Problem.Fixed.P7d_fixed_vectors
    (fun x => ((arrivalValue w x + C : ℚ) : ℝ)) (fun x => by exact_mod_cast (hpos x).le) hne
    (1 / 4) (by norm_num) hψeq
  refine ⟨arrivalValue w (vEmpty, 0), fun τ => ?_⟩
  rw [hwφ τ]
  have h1 : ((arrivalValue w τ.1.1 + C : ℚ) : ℝ) = ((arrivalValue w (vEmpty, 0) + C : ℚ) : ℝ) :=
    (hc τ.1.1).trans (hc (vEmpty, 0)).symm
  have h2 := Rat.cast_injective h1
  linarith

set_option maxRecDepth 20000 in
/-- **The stationary turn weight.** A distribution on the turns that the matrix of the turns leaves
unchanged is one over the number of the turns on every turn. -/
theorem stationary_turns (w : Turn → ℚ) (hw : turnWalk.mulVec w = w) (hsum : ∑ τ, w τ = 1) :
    ∀ τ, w τ = ((Fintype.card Turn : ℚ))⁻¹ := by
  obtain ⟨c, hc⟩ := turnWalk_fixed_const w hw
  have hs : ∑ τ, w τ = (Fintype.card Turn : ℚ) * c := by
    rw [Finset.sum_congr rfl (fun τ _ => hc τ), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card Turn : ℚ) * c = 1 := by rw [← hs, hsum]
  have hn : (Fintype.card Turn : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  intro τ
  rw [hc τ]
  calc c = ((Fintype.card Turn : ℚ))⁻¹ * ((Fintype.card Turn : ℚ) * c) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = ((Fintype.card Turn : ℚ))⁻¹ := by rw [h1, mul_one]

/-- One over the number of the turns is `1/320`. -/
theorem inv_card_turn : ((Fintype.card Turn : ℚ))⁻¹ = 1 / 320 := by
  rw [card_turn]
  norm_num

/-- The stationary turn weight, its value: `1/320`. -/
theorem stationary_turns_value (w : Turn → ℚ) (hw : turnWalk.mulVec w = w) (hsum : ∑ τ, w τ = 1) :
    ∀ τ, w τ = 1 / 320 := fun τ => by
  rw [stationary_turns w hw hsum τ, inv_card_turn]

/-- **Every turn once.** Let `v τ` be the mean number of occurrences of the turn `τ ≠ e` between two
successive occurrences of the turn `e`: the solution of the equations of first passage
`v τ = P τ e + ∑_{σ ≠ e} P τ σ · v σ`. Then `v τ = 1` for every `τ ≠ e`, and these equations have no
other solution. -/
theorem mean_visits_eq_one (e : Turn) (v : Turn → ℚ)
    (hv : ∀ τ, τ ≠ e → v τ = turnWalk τ e + ∑ σ ∈ Finset.univ.erase e, turnWalk τ σ * v σ) :
    ∀ τ, τ ≠ e → v τ = 1 := by
  -- `w = v - 1` away from `e`, and `w e = 0`
  set w : Turn → ℚ := fun τ => (v τ - 1) - (if τ = e then v e - 1 else 0) with hw
  have hwe : w e = 0 := by simp [hw]
  have hwne : ∀ τ, τ ≠ e → w τ = v τ - 1 := fun τ h => by simp [hw, h]
  -- the matrix applied to `w`, written with sums over all the turns
  have hPw : ∀ τ, turnWalk.mulVec w τ =
      ∑ σ, turnWalk τ σ * v σ - 1 - turnWalk τ e * (v e - 1) := by
    intro τ
    have e1 : ∑ σ, turnWalk τ σ * w σ = ∑ σ, turnWalk τ σ * (v σ - 1) -
        ∑ σ, turnWalk τ σ * (if σ = e then v e - 1 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [hw]
      ring
    have e2 : ∑ σ, turnWalk τ σ * (if σ = e then v e - 1 else 0) = turnWalk τ e * (v e - 1) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e3 : ∑ σ, turnWalk τ σ * (v σ - 1) = ∑ σ, turnWalk τ σ * v σ - 1 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, turnWalk_row_sum]
    rw [mulVec_apply_eq, e1, e2, e3]
  -- away from `e` the matrix leaves `w` unchanged: these are the equations of first passage
  have hfix_ne : ∀ τ, τ ≠ e → turnWalk.mulVec w τ = w τ := by
    intro τ hτ
    have h := hv τ hτ
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ e)] at h
    rw [hPw τ, hwne τ hτ]
    linarith
  -- summed over the turns, `P w` and `w` agree, the columns of `P` adding up to one
  have htot : ∑ τ, turnWalk.mulVec w τ = ∑ σ, w σ := by
    simp only [mulVec_apply_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul, turnWalk_col_sum, one_mul]
  -- hence they agree at `e` as well
  have hfix_e : turnWalk.mulVec w e = w e := by
    have hg : ∀ τ, turnWalk.mulVec w τ - w τ =
        if τ = e then turnWalk.mulVec w e - w e else 0 := by
      intro τ
      by_cases h : τ = e
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h, hfix_ne τ h, sub_self]
    have hs : ∑ τ, (turnWalk.mulVec w τ - w τ) =
        ∑ τ, (if τ = e then turnWalk.mulVec w e - w e else 0) :=
      Finset.sum_congr rfl fun τ _ => hg τ
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ e), Finset.sum_sub_distrib, htot,
      sub_self] at hs
    linarith
  have hfix : turnWalk.mulVec w = w := by
    funext τ
    by_cases h : τ = e
    · rw [h]
      exact hfix_e
    · exact hfix_ne τ h
  obtain ⟨c, hc⟩ := turnWalk_fixed_const w hfix
  intro τ hτ
  have h1 := hc τ
  have h2 := hc e
  rw [hwe] at h2
  rw [hwne τ hτ] at h1
  linarith

/-! ## A rational matrix whose columns add up to one, read in the complex numbers -/

section Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`1 - P + 𝟙𝟙ᵀ/m` is invertible** for a rational matrix `P` on `m` states whose columns add up to one
and whose fixed vectors are constant. -/
theorem det_ne_zero_of_fixed_const [Nonempty ι] (P : Matrix ι ι ℚ) (hcol : ∀ j, ∑ i, P i j = 1)
    (hfix : ∀ v : ι → ℚ, P.mulVec v = v → ∃ c : ℚ, ∀ i, v i = c) :
    (1 - P + Matrix.of fun _ _ : ι => ((Fintype.card ι : ℚ))⁻¹).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hn : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the entries of `(1 - P + 𝟙𝟙ᵀ/m) v`
  have hNv : (1 - P + Matrix.of fun _ _ : ι => ((Fintype.card ι : ℚ))⁻¹).mulVec v =
      v - P.mulVec v + fun _ => ((Fintype.card ι : ℚ))⁻¹ * ∑ j, v j := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  have hentry : ∀ i, v i - P.mulVec v i + ((Fintype.card ι : ℚ))⁻¹ * ∑ j, v j = 0 := by
    intro i
    have h := congrFun hv i
    rw [hNv] at h
    exact h
  -- summed over the states: the columns of `P` add up to one
  have hsumP : ∑ i, P.mulVec v i = ∑ j, v j := by
    simp only [mulVec_apply_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  have hS : ∑ j, v j = 0 := by
    have h1 : ∑ i, (v i - P.mulVec v i + ((Fintype.card ι : ℚ))⁻¹ * ∑ j, v j) = 0 :=
      Finset.sum_eq_zero fun i _ => hentry i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumP, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul] at h1
    linarith
  -- hence `P v = v`, so `v` is constant, and its sum is zero
  have hPv : P.mulVec v = v := by
    funext i
    have h := hentry i
    rw [hS, mul_zero, add_zero, sub_eq_zero] at h
    exact h.symm
  obtain ⟨c, hc⟩ := hfix v hPv
  have hc0 : c = 0 := by
    have h1 : ∑ j, v j = (Fintype.card ι : ℚ) * c := by
      rw [Finset.sum_congr rfl fun j _ => hc j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hS] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hn
  exact hv0 (funext fun i => by simp [hc i, hc0])

/-- `K(1) + 𝟙𝟙ᵀ/m` of a rational matrix read in `ℂ` is the image of `1 - P + 𝟙𝟙ᵀ/m`. -/
theorem kernel_add_eq_map (P : Matrix ι ι ℚ) :
    Kernel.kernel (P.map (Rat.cast : ℚ → ℂ)) 1 +
        Matrix.vecMulVec (fun _ => ((Fintype.card ι : ℕ) : ℂ)⁻¹) (fun _ => (1 : ℂ)) =
      (1 - P + Matrix.of fun _ _ : ι => ((Fintype.card ι : ℚ))⁻¹).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp only [Kernel.kernel_def, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- **`det (1 - P + 𝟙𝟙ᵀ/m) ≠ 0` passes to the complex numbers**: for a rational matrix whose columns add up
to one and whose fixed vectors are constant, `K(1) + 𝟙𝟙ᵀ/m` of the matrix read in `ℂ` is a unit. -/
theorem isUnit_of_fixed_const [Nonempty ι] (P : Matrix ι ι ℚ) (hcol : ∀ j, ∑ i, P i j = 1)
    (hfix : ∀ v : ι → ℚ, P.mulVec v = v → ∃ c : ℚ, ∀ i, v i = c) :
    IsUnit (Kernel.kernel (P.map (Rat.cast : ℚ → ℂ)) 1 +
      Matrix.vecMulVec (fun _ => ((Fintype.card ι : ℕ) : ℂ)⁻¹) (fun _ => (1 : ℂ))) := by
  rw [kernel_add_eq_map, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have e : ((1 - P + Matrix.of fun _ _ : ι => ((Fintype.card ι : ℚ))⁻¹).map (Rat.cast : ℚ → ℂ)).det =
      (((1 - P + Matrix.of fun _ _ : ι => ((Fintype.card ι : ℚ))⁻¹).det : ℚ) : ℂ) := by
    have h := (RingHom.map_det (Rat.castHom ℂ)
      (1 - P + Matrix.of fun _ _ : ι => ((Fintype.card ι : ℚ))⁻¹)).symm
    rw [RingHom.mapMatrix_apply] at h
    exact h
  rw [e]
  exact_mod_cast det_ne_zero_of_fixed_const P hcol hfix

end Chain

/-! ## The unit root is simple -/

/-- The matrix of the turns read in the complex numbers. -/
noncomputable def turnWalkC : Matrix Turn Turn ℂ := turnWalk.map (Rat.cast : ℚ → ℂ)

theorem turnWalkC_row_sum (i : Turn) : ∑ j, turnWalkC i j = 1 := by
  have h := turnWalk_row_sum i
  simp only [turnWalkC, Matrix.map_apply]
  exact_mod_cast h

theorem turnWalkC_col_sum (j : Turn) : ∑ i, turnWalkC i j = 1 := by
  have h := turnWalk_col_sum j
  simp only [turnWalkC, Matrix.map_apply]
  exact_mod_cast h

/-- **The unit root of the matrix of the turns is simple**, with the right vector one over the number of the
turns on every turn and the left vector `𝟙`. -/
theorem simpleRoot :
    OneDenominator.SimpleRoot turnWalkC 1 (fun _ => ((Fintype.card Turn : ℂ))⁻¹) (fun _ => 1) :=
  OneDenominator.simpleRoot_unitSums (T := turnWalkC) (m := Fintype.card Turn) rfl Fintype.card_pos
    turnWalkC_row_sum turnWalkC_col_sum
    (isUnit_of_fixed_const turnWalk turnWalk_col_sum turnWalk_fixed_const)

end ClosedDescription.TurnWalk
