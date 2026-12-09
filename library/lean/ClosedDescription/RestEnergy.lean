import Mathlib
import Problem.Graph
import Problem.Fixed
import Problem.FirstSteps
import Problem.System

/-!
# The rest energy of a complete return

The sixteen joint outcomes are the vertices `Vtx` of `Problem.Graph`; an arrival is a vertex with the
line by which it was reached (`Flag`); a *turn* is an arrival followed by a departure along another
line. The reference turn `e` arrives at the origin `o = ∅` along `k` and leaves along `h`.

Between two occurrences of `e` the phase of a complete return advances, in units of the phase of the
turn, by the sum of three terms, each fixed by the walk:

* the mean number of detections, `6 M + M_h = 1836` (`sum_detections`, `mean_visits_eq_one`,
  `mean_detections`);
* the logarithm of the transmission at the recorded endpoint, `(1/6) ln (5/2)` (`transmissionLog`,
  with `channel_weight` and `transmission_spectrum`);
* the lowest level of the turn coupled to its own field, the negative root of
  `s + a⁵ + a⁶ H_b(s) = 0` with `a = 5/38` and `H_b(s) = (3/2)/(4 - s) + (1/2)/(8 - s)`
  (`resolvent_source`, `response_source`, `level_unique`, `level_enclosure`).

Their sum is the rest energy of the complete return in units of the energy of the turn,
`restEnergyRatio`, and `restEnergyRatio_enclosure` gives it to twelve decimal places:
`1836.152673412073 < R < 1836.152673412075`.

Thing: two systems at rest; a complete return (a first return to a turn with its three records); for the field of a source: a turn as a source, read by a second turn.
Unknown: the numbers; for the field of a source: the field of a source.
Uses: `B`, `Vtx`; `response`.
Gives: `RestEnergy.Turn`, `RestEnergy.detections`, `RestEnergy.sum_detections` (`1836`), `RestEnergy.mean_visits_eq_one`; `RestEnergy.transmissionLog_enclosure`; `RestEnergy.level_unique`, `RestEnergy.level_enclosure`; `RestEnergy.restEnergyRatio_enclosure`; for the field of a source: `RestEnergy.resolvent_source`, `RestEnergy.response_source`, `RestEnergy.response` (`H_b`).
-/

namespace ClosedDescription.RestEnergy

open Problem.Graph Finset

/-! ## Turns and the count of detections -/

/-- A turn: an arrival followed by a departure along a line other than the line of arrival. -/
abbrev Turn : Type := {q : Flag × Fin 5 // q.2 ≠ q.1.2}

/-- There are `80 × 4 = 320` turns. -/
theorem card_turn : Fintype.card Turn = 320 := by
  decide +kernel

/-- The arrival to which a turn leads. -/
def Turn.target (τ : Turn) : Flag := (step τ.1.1.1 τ.1.2, τ.1.2)

/-- The arrivals that the source records: the five arrivals at the origin and the arrival at the other
end of the departure edge. -/
def sourceArrivals (h : Fin 5) : Finset Flag :=
  univ.filter fun x => x.1.1 = ∅ ∨ (x.1.1 = g h ∧ x.2 = h)

/-- The source records six arrivals. -/
theorem card_sourceArrivals : ∀ h : Fin 5, (sourceArrivals h).card = 6 := by
  decide +kernel

/-- The source arrivals are the complement of the retained arrivals of `Problem.FirstSteps`. -/
theorem sourceArrivals_eq_compl (h : Fin 5) : sourceArrivals h = (Problem.FirstSteps.K h)ᶜ := by
  ext x
  simp only [sourceArrivals, Problem.FirstSteps.K, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_univ, true_and, ne_eq]
  tauto

/-- The detections counted on a turn: on a turn that starts outside the source arrivals, one for each of
the six source arrivals and one more for a departure along `h`; none on a turn that starts in them. -/
def detections (h : Fin 5) (τ : Turn) : ℕ :=
  if τ.1.1 ∈ sourceArrivals h then 0 else 6 + (if τ.1.2 = h then 1 else 0)

/-- The detections on a turn, read off the arrival at which it starts. -/
theorem detections_eq (h : Fin 5) (τ : Turn) :
    detections h τ =
      if τ.1.1.1.1 = ∅ ∨ (τ.1.1.1.1 = g h ∧ τ.1.1.2 = h) then 0
      else 6 + (if τ.1.2 = h then 1 else 0) := by
  simp only [detections, sourceArrivals, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Summed over the turns the detections are `6 M + M_h = 6 × 296 + 60 = 1836`. -/
theorem sum_detections : ∀ h : Fin 5, ∑ τ : Turn, detections h τ = 1836 := by
  intro h
  simp only [detections_eq]
  revert h
  decide +kernel

/-! ## Every turn occurs once, on average, between two occurrences of a given turn -/

/-- The walk on the turns: a turn is followed by each of the four turns that start where it leads, with
the probability `1/4`. The entry `turnWalk τ' τ` is the probability of `τ'` after `τ`. -/
def turnWalk : Matrix Turn Turn ℚ :=
  Matrix.of fun τ' τ => if τ'.1.1 = τ.target then 1 / 4 else 0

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

theorem turnWalk_col_sum (τ : Turn) : ∑ τ', turnWalk τ' τ = 1 := by
  simp only [turnWalk, Matrix.of_apply]
  rw [sum_turn (fun y _ => if y = τ.target then (1 / 4 : ℚ) else 0),
    Fintype.sum_eq_single τ.target]
  · rw [ite_eq_left rfl, sum_ne_const]
    norm_num
  · intro y hy
    rw [ite_eq_right hy]
    simp

theorem turnWalk_row_sum (τ' : Turn) : ∑ τ, turnWalk τ' τ = 1 := by
  simp only [turnWalk, Matrix.of_apply]
  rw [sum_turns_to τ'.1.1 (fun _ => (1 / 4 : ℚ)), ← Finset.sum_mul]
  have hrow : ∑ y, (B τ'.1.1 y : ℚ) = 4 := by
    rw [← Nat.cast_sum, row_sums]
    norm_num
  rw [hrow]
  norm_num

/-- The value at an arrival of a vector on the turns: a quarter of its sum over the turns that lead
there. -/
def arrivalValue (w : Turn → ℚ) (x : Flag) : ℚ :=
  (1 / 4) * ∑ τ : Turn, (if x = τ.target then w τ else 0)

/-- A vector that the walk on the turns leaves unchanged is constant. -/
theorem turnWalk_fixed_const (w : Turn → ℚ) (hw : turnWalk.mulVec w = w) :
    ∃ c : ℚ, ∀ τ, w τ = c := by
  -- the value at a turn is the value at the arrival at which it starts
  have hwφ : ∀ τ', w τ' = arrivalValue w τ'.1.1 := by
    intro τ'
    rw [← congrFun hw τ', mulVec_apply_eq, arrivalValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [turnWalk, Matrix.of_apply]
    split_ifs <;> ring
  -- on the arrivals it is fixed by `B / 4`
  have hφB : ∀ x, arrivalValue w x = (1 / 4) * ∑ y, (B x y : ℚ) * arrivalValue w y := by
    intro x
    have hs : ∑ τ : Turn, (if x = τ.target then w τ else 0) =
        ∑ τ : Turn, (if x = τ.target then arrivalValue w τ.1.1 else 0) := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hwφ τ]
    rw [← sum_turns_to x (arrivalValue w), arrivalValue, hs]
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

/-- **Every turn once.** Let `v τ` be the mean number of occurrences of the turn `τ ≠ e` between two
successive occurrences of the turn `e`: the solution of the equations of first passage
`v τ = P τ e + ∑_{σ ≠ e} P τ σ · v σ`. Then `v τ = 1` for every `τ ≠ e`, and these equations have no
other solution. -/
theorem mean_visits_eq_one (e : Turn) (v : Turn → ℚ)
    (hv : ∀ τ, τ ≠ e → v τ = turnWalk τ e + ∑ σ ∈ univ.erase e, turnWalk τ σ * v σ) :
    ∀ τ, τ ≠ e → v τ = 1 := by
  -- `w = v - 1` away from `e`, and `w e = 0`
  set w : Turn → ℚ := fun τ => (v τ - 1) - (if τ = e then v e - 1 else 0) with hw
  have hwe : w e = 0 := by simp [hw]
  have hwne : ∀ τ, τ ≠ e → w τ = v τ - 1 := fun τ h => by simp [hw, h]
  -- the walk applied to `w`, written with sums over all the turns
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
  -- away from `e` the walk leaves `w` unchanged: these are the equations of first passage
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

/-- The reference turn: it arrives at the origin along `k` and leaves along `h`. -/
def referenceTurn (h k : Fin 5) (hk : h ≠ k) : Turn := ⟨((vEmpty, k), h), hk⟩

/-- The reference turn starts in the source arrivals and carries no detection. -/
theorem detections_referenceTurn (h k : Fin 5) (hk : h ≠ k) :
    detections h (referenceTurn h k hk) = 0 := by
  rw [detections_eq]
  simp [referenceTurn, vEmpty]

/-- **The mean number of detections** between two occurrences of the reference turn is `1836`. -/
theorem mean_detections (h k : Fin 5) (hk : h ≠ k) (v : Turn → ℚ)
    (hv : ∀ τ, τ ≠ referenceTurn h k hk →
      v τ = turnWalk τ (referenceTurn h k hk) +
        ∑ σ ∈ univ.erase (referenceTurn h k hk), turnWalk τ σ * v σ) :
    ∑ τ ∈ univ.erase (referenceTurn h k hk), (detections h τ : ℚ) * v τ +
        (detections h (referenceTurn h k hk) : ℚ) = 1836 := by
  have hv1 := mean_visits_eq_one _ v hv
  have h0 := detections_referenceTurn h k hk
  -- every turn is met once, and the reference turn carries no detection
  have hall : ∀ τ, (detections h τ : ℚ) * v τ = (detections h τ : ℚ) := by
    intro τ
    by_cases hτ : τ = referenceTurn h k hk
    · rw [hτ, h0]
      simp
    · rw [hv1 τ hτ, mul_one]
  have hs : ∑ τ, (detections h τ : ℚ) * v τ = ∑ τ, (detections h τ : ℚ) :=
    Finset.sum_congr rfl fun τ _ => hall τ
  have hS : ∑ τ, (detections h τ : ℚ) = 1836 := by exact_mod_cast sum_detections h
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hs, hS, h0]
  simp

/-! ## The transmission at the recorded endpoint -/

/-- The endpoint channel of one passage through the origin, not normalized: `(A - 1) δ_o`, with the
entry `-1` at the origin and `+1` at each of its five neighbours. -/
def channel : Vtx → ℚ := (G.adjMatrix ℚ - 1).mulVec (Pi.single vEmpty 1)

/-- The channel at a vertex: `+1` at the neighbours of the origin, `-1` at the origin. -/
theorem channel_apply (S : Vtx) :
    channel S = (if G.Adj S vEmpty then 1 else 0) - (if S = vEmpty then 1 else 0) := by
  rw [channel, mulVec_apply_eq]
  simp only [Matrix.sub_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The channel has squared norm six, and the origin carries one sixth of it. -/
theorem channel_weight : ∑ S : Vtx, channel S ^ 2 = 6 ∧ channel vEmpty ^ 2 = 1 := by
  have key : ∑ S : Vtx,
      ((if G.Adj S vEmpty then 1 else 0) - (if S = vEmpty then 1 else 0) : ℤ) ^ 2 = 6 := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · simp only [channel_apply]
    have h := congrArg (Int.cast : ℤ → ℚ) key
    simp only [Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Int.cast_ofNat] at h
    exact h
  · rw [channel_apply]
    simp

/-- The projector on the channel. -/
def channelProjector : Matrix Vtx Vtx ℚ := Matrix.of fun S T => channel S * channel T / 6

/-- The transmission of one passage: the amplitude `2/5` of a change of line at a junction of five on
the channel, and one on its complement. -/
def transmission : Matrix Vtx Vtx ℚ := 1 - (3 / 5 : ℚ) • channelProjector

/-- The transmission has the value `2/5` on the channel and `1` on its orthogonal complement, and the
origin has the weight `1/6` on the channel. -/
theorem transmission_spectrum :
    channelProjector * channelProjector = channelProjector ∧
      transmission = (1 - channelProjector) + (2 / 5 : ℚ) • channelProjector ∧
      channelProjector vEmpty vEmpty = 1 / 6 := by
  obtain ⟨h6, h1⟩ := channel_weight
  refine ⟨?_, ?_, ?_⟩
  · ext S U
    simp only [Matrix.mul_apply, channelProjector, Matrix.of_apply]
    calc ∑ T, channel S * channel T / 6 * (channel T * channel U / 6)
        = channel S * channel U / 36 * ∑ T, channel T ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          ring
      _ = channel S * channel U / 6 := by
          rw [h6]
          ring
  · ext S U
    simp only [transmission, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [channelProjector, Matrix.of_apply]
    rw [← pow_two, h1]

/-- The logarithm of the transmission in the recorded state at the origin, with the sign of a rest
energy: `-⟨o| ln T |o⟩ = -(1/6) ln (2/5) = (1/6) ln (5/2)`. -/
noncomputable def transmissionLog : ℝ := (1 / 6) * Real.log (5 / 2)

theorem transmissionLog_eq : transmissionLog = -((1 / 6) * Real.log (2 / 5)) := by
  unfold transmissionLog
  rw [show (2 / 5 : ℝ) = (5 / 2)⁻¹ by norm_num, Real.log_inv]
  ring

/-- The series of `ln ((1 + x)/(1 - x)) = 2 ∑ x^(2k+1)/(2k+1)` for `0 ≤ x < 1`: the partial sum of `n`
terms lies below the value, and the tail lies below the geometric bound
`2 x^(2n+1) / ((2n+1)(1 - x²))`. -/
theorem log_series_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) ≤
        Real.log (1 + x) - Real.log (1 - x) ∧
      Real.log (1 + x) - Real.log (1 - x) ≤
        ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) +
          2 * x ^ (2 * n + 1) / (2 * n + 1) * (1 - x ^ 2)⁻¹ := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hf := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hnn : ∀ k : ℕ, 0 ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) := fun k =>
    mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hx0 _)
  refine ⟨sum_le_hasSum (range n) (fun k _ => hnn k) hf, ?_⟩
  have htail := (hasSum_nat_add_iff' n).mpr hf
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left
    (2 * x ^ (2 * n + 1) / (2 * n + 1))
  have hle : ∀ k : ℕ, 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * x ^ (2 * (k + n) + 1) ≤
      2 * x ^ (2 * n + 1) / (2 * n + 1) * (x ^ 2) ^ k := by
    intro k
    have e : x ^ (2 * (k + n) + 1) = x ^ (2 * n + 1) * (x ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e]
    have hpos : 0 ≤ x ^ (2 * n + 1) * (x ^ 2) ^ k :=
      mul_nonneg (pow_nonneg hx0 _) (pow_nonneg (sq_nonneg x) _)
    have hd : (1 : ℝ) / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ k)
        ≤ 2 * (1 / (2 * (n : ℝ) + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hpos
      _ = 2 * x ^ (2 * n + 1) / (2 * n + 1) * (x ^ 2) ^ k := by ring
  have h := hasSum_le hle htail hgeo
  linarith

/-- `5/2 = (1 + 3/7)/(1 - 3/7)`. -/
theorem log_five_halves_eq :
    Real.log (5 / 2) = Real.log (1 + 3 / 7) - Real.log (1 - 3 / 7) := by
  rw [← Real.log_div (by norm_num : (1 + 3 / 7 : ℝ) ≠ 0) (by norm_num : (1 - 3 / 7 : ℝ) ≠ 0)]
  norm_num

set_option maxHeartbeats 1000000 in
/-- Eighteen terms of the series at `x = 3/7`: `0.916290731874 < ln (5/2)`. -/
theorem log_five_halves_lower : (916290731874 / 1000000000000 : ℝ) < Real.log (5 / 2) := by
  have h := (log_series_bounds (3 / 7) (by norm_num) (by norm_num) 18).1
  rw [← log_five_halves_eq] at h
  refine lt_of_lt_of_le ?_ h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

set_option maxHeartbeats 1000000 in
/-- Eighteen terms of the series at `x = 3/7` and the tail bound: `ln (5/2) < 0.9162907318746`. -/
theorem log_five_halves_upper : Real.log (5 / 2) < 9162907318746 / 10000000000000 := by
  have h := (log_series_bounds (3 / 7) (by norm_num) (by norm_num) 18).2
  rw [← log_five_halves_eq] at h
  refine lt_of_le_of_lt h ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- `0.1527151219790 < (1/6) ln (5/2) < 0.1527151219791`. -/
theorem transmissionLog_enclosure :
    (0.1527151219790 : ℝ) < transmissionLog ∧ transmissionLog < 0.1527151219791 := by
  have h1 := log_five_halves_lower
  have h2 := log_five_halves_upper
  have e1 : (0.1527151219790 : ℝ) = 1527151219790 / 10000000000000 := by norm_num
  have e2 : (0.1527151219791 : ℝ) = 1527151219791 / 10000000000000 := by norm_num
  unfold transmissionLog
  rw [e1, e2]
  constructor <;> linarith

/-! ## The field of the turn at its own endpoints -/

/-- The Laplacian of the graph of the joint outcomes, `L = 5 - A`. -/
def laplacian : Matrix Vtx Vtx ℚ := (5 : ℚ) • (1 : Matrix Vtx Vtx ℚ) - G.adjMatrix ℚ

/-- The source of a turn: the difference of its two endpoints, `δ_F - δ_o`. -/
def source (F : Vtx) : Vtx → ℚ := Pi.single F 1 - Pi.single vEmpty 1

/-- A matrix applied to the source: the difference of two of its columns. -/
theorem mulVec_source (M : Matrix Vtx Vtx ℚ) (F S : Vtx) :
    M.mulVec (source F) S = M S F - M S vEmpty := by
  rw [mulVec_apply_eq]
  simp only [source, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The source against a vector: the difference of its values at the two endpoints. -/
theorem source_dotProduct (F : Vtx) (v : Vtx → ℚ) : source F ⬝ᵥ v = v F - v vEmpty := by
  simp only [dotProduct, source, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The graph of the joint outcomes is strongly regular with the parameters `(16, 5, 0, 2)`:
`A² = 3 - 2 A + 2 J`. -/
theorem adj_sq_int : ∀ S U : Vtx,
    ∑ T, G.adjMatrix ℤ S T * G.adjMatrix ℤ T U =
      3 * (if S = U then 1 else 0) - 2 * G.adjMatrix ℤ S U + 2 := by
  decide +kernel

theorem adjMatrix_rat (S T : Vtx) : G.adjMatrix ℚ S T = ((G.adjMatrix ℤ S T : ℤ) : ℚ) := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- `A² = 3 - 2 A + 2 J` over the rationals. -/
theorem adj_sq_sum (S U : Vtx) :
    ∑ T, G.adjMatrix ℚ S T * G.adjMatrix ℚ T U =
      3 * (if S = U then 1 else 0) - 2 * G.adjMatrix ℚ S U + 2 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (adj_sq_int S U)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_zero, ← adjMatrix_rat] at h
  exact h

/-- On the source, of sum zero, `A² b = 3 b - 2 A b`, i.e. `(A - 1)(A + 3) b = 0`. -/
theorem adj_sq_source (F S : Vtx) :
    (G.adjMatrix ℚ).mulVec ((G.adjMatrix ℚ).mulVec (source F)) S =
      3 * source F S - 2 * (G.adjMatrix ℚ).mulVec (source F) S := by
  rw [mulVec_apply_eq (G.adjMatrix ℚ) ((G.adjMatrix ℚ).mulVec (source F)) S]
  simp only [mulVec_source]
  simp only [mul_sub, Finset.sum_sub_distrib, adj_sq_sum, source, Pi.sub_apply, Pi.single_apply]
  ring

/-- The field of the source in closed form:
`(L - s) ((7 - s) b + A b) = (4 - s)(8 - s) b` for `b = δ_F - δ_o`, for every vertex `F`. -/
theorem resolvent_source (F : Vtx) (s : ℚ) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℚ)).mulVec
        ((7 - s) • source F + (G.adjMatrix ℚ).mulVec (source F)) =
      ((4 - s) * (8 - s)) • source F := by
  funext S
  have hA := adj_sq_source F S
  simp only [laplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hA]
  ring

/-- A vertex two steps from the origin is not the origin and is not joined to it. -/
theorem two_set_facts : ∀ F : Vtx, F.1.card = 2 → F ≠ vEmpty ∧ ¬ G.Adj F vEmpty := by
  decide +kernel

/-- The response of the source to itself: `b · ((7 - s) b + A b) = 2 (7 - s)`. -/
theorem response_source (F : Vtx) (hF : F.1.card = 2) (s : ℚ) :
    source F ⬝ᵥ ((7 - s) • source F + (G.adjMatrix ℚ).mulVec (source F)) = 2 * (7 - s) := by
  obtain ⟨hFo, hadj⟩ := two_set_facts F hF
  have hadj' : ¬ G.Adj vEmpty F := fun h => hadj h.symm
  have h1 : source F F = 1 := by simp [source, hFo]
  have h2 : source F vEmpty = -1 := by simp [source, hFo.symm]
  have h3 : (G.adjMatrix ℚ).mulVec (source F) F = 0 := by
    rw [mulVec_source]
    simp [SimpleGraph.adjMatrix_apply, hadj]
  have h4 : (G.adjMatrix ℚ).mulVec (source F) vEmpty = 0 := by
    rw [mulVec_source]
    simp [SimpleGraph.adjMatrix_apply, hadj']
  rw [source_dotProduct]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4]
  ring

/-- `H_b(s) = b · (L - s)⁻¹ b = (3/2)/(4 - s) + (1/2)/(8 - s)`. -/
noncomputable def response (s : ℝ) : ℝ := (3 / 2) / (4 - s) + (1 / 2) / (8 - s)

theorem response_eq (s : ℝ) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    response s = 2 * (7 - s) / ((4 - s) * (8 - s)) := by
  have h4' : (4 : ℝ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have h8' : (8 : ℝ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h8)
  unfold response
  rw [div_add_div _ _ h4' h8']
  congr 1
  ring

/-! ## The lowest level -/

/-- The weight of a signed first return in units of the transmission per line: `a = -(5/2) Φ(1) =
5/38`. -/
def returnWeight : ℚ := 5 / 38

theorem returnWeight_eq : (returnWeight : ℝ) = -(5 / 2) * Problem.System.Phiz 1 := by
  rw [Problem.System.Phi_one, returnWeight]
  norm_num

/-- The equation of the level of the turn coupled to its own field: the direct return of the turn has
the amplitude `(-a)⁵` and the emission and the reception of its field `(-a)³` each. -/
noncomputable def levelEquation (s : ℝ) : ℝ :=
  s + (5 / 38 : ℝ) ^ 5 + (5 / 38 : ℝ) ^ 6 * response s

/-- The response increases below the first pole. -/
theorem response_lt_of_lt {s t : ℝ} (hst : s < t) (ht : t < 4) : response s < response t := by
  have h4s : (0 : ℝ) < 4 - s := by linarith
  have h4t : (0 : ℝ) < 4 - t := by linarith
  have h8s : (0 : ℝ) < 8 - s := by linarith
  have h8t : (0 : ℝ) < 8 - t := by linarith
  have h1 : 0 < (3 / 2 : ℝ) / (4 - t) - (3 / 2) / (4 - s) := by
    rw [div_sub_div _ _ h4t.ne' h4s.ne']
    apply div_pos
    · linarith
    · exact mul_pos h4t h4s
  have h2 : 0 < (1 / 2 : ℝ) / (8 - t) - (1 / 2) / (8 - s) := by
    rw [div_sub_div _ _ h8t.ne' h8s.ne']
    apply div_pos
    · linarith
    · exact mul_pos h8t h8s
  unfold response
  linarith

/-- The equation of the level increases strictly below the first pole. -/
theorem levelEquation_lt_of_lt {s t : ℝ} (hst : s < t) (ht : t < 4) :
    levelEquation s < levelEquation t := by
  have h := response_lt_of_lt hst ht
  have ha : (0 : ℝ) < (5 / 38) ^ 6 := by positivity
  have hm : 0 < (5 / 38 : ℝ) ^ 6 * (response t - response s) := mul_pos ha (by linarith)
  have e : levelEquation t - levelEquation s =
      (t - s) + (5 / 38 : ℝ) ^ 6 * (response t - response s) := by
    unfold levelEquation
    ring
  linarith

theorem levelEquation_continuousOn : ContinuousOn levelEquation (Set.Iio 4) := by
  have h4 : ∀ x ∈ Set.Iio (4 : ℝ), (4 : ℝ) - x ≠ 0 := fun x hx =>
    (sub_pos.2 (show x < 4 from hx)).ne'
  have h8 : ∀ x ∈ Set.Iio (4 : ℝ), (8 : ℝ) - x ≠ 0 := fun x hx =>
    (sub_pos.2 (show x < 8 from lt_trans hx (by norm_num))).ne'
  have hr : ContinuousOn response (Set.Iio 4) := by
    show ContinuousOn (fun s : ℝ => (3 / 2) / (4 - s) + (1 / 2) / (8 - s)) (Set.Iio 4)
    exact (continuousOn_const.div₀ (continuousOn_const.sub continuousOn_id) h4).add
      (continuousOn_const.div₀ (continuousOn_const.sub continuousOn_id) h8)
  show ContinuousOn (fun s : ℝ => s + (5 / 38 : ℝ) ^ 5 + (5 / 38 : ℝ) ^ 6 * response s) (Set.Iio 4)
  exact (continuousOn_id.add continuousOn_const).add (continuousOn_const.mul hr)

/-- A root of the equation of the level in `(-4.17099052567125e-5, -4.17099052567124e-5)`, by the
intermediate value theorem; the values at the two ends are evaluated in exact rational arithmetic. -/
theorem exists_root_in_enclosure :
    ∃ c ∈ Set.Ioo (-4.17099052567125e-5 : ℝ) (-4.17099052567124e-5), levelEquation c = 0 := by
  have hlo : levelEquation (-4.17099052567125e-5) < 0 := by
    unfold levelEquation response
    norm_num
  have hhi : 0 < levelEquation (-4.17099052567124e-5) := by
    unfold levelEquation response
    norm_num
  have hsub : Set.Icc (-4.17099052567125e-5 : ℝ) (-4.17099052567124e-5) ⊆ Set.Iio 4 := by
    intro x hx
    exact lt_of_le_of_lt hx.2 (by norm_num)
  exact intermediate_value_Ioo (by norm_num) (levelEquation_continuousOn.mono hsub) ⟨hlo, hhi⟩

/-- The equation has exactly one negative root. -/
theorem level_unique : ∃! s : ℝ, s < 0 ∧ levelEquation s = 0 := by
  obtain ⟨c, hc, hc0⟩ := exists_root_in_enclosure
  have hcneg : c < 0 := lt_trans hc.2 (by norm_num)
  refine ⟨c, ⟨hcneg, hc0⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  rcases lt_trichotomy y c with h | h | h
  · exfalso
    have := levelEquation_lt_of_lt h (by linarith)
    linarith
  · exact h
  · exfalso
    have := levelEquation_lt_of_lt h (by linarith)
    linarith

/-- The lowest level. -/
noncomputable def level : ℝ := Classical.choose level_unique.exists

theorem level_neg : level < 0 := by
  exact (Classical.choose_spec level_unique.exists).1

theorem level_root : levelEquation level = 0 := by
  exact (Classical.choose_spec level_unique.exists).2

/-- `-4.17099052567125e-5 < s* < -4.17099052567124e-5`. -/
theorem level_enclosure :
    (-4.17099052567125e-5 : ℝ) < level ∧ level < -4.17099052567124e-5 := by
  obtain ⟨c, hc, hc0⟩ := exists_root_in_enclosure
  have hcneg : c < 0 := lt_trans hc.2 (by norm_num)
  have hlc : level = c := level_unique.unique ⟨level_neg, level_root⟩ ⟨hcneg, hc0⟩
  rw [hlc]
  exact hc

/-! ## The rest energy -/

/-- The rest energy of the complete return in units of the energy of the turn: the mean number of
detections, the logarithm of the transmission and the lowest level. -/
noncomputable def restEnergyRatio : ℝ := 1836 + transmissionLog + level

/-- **The rest energy of the complete return**, to twelve decimal places. -/
theorem restEnergyRatio_enclosure :
    (1836.152673412073 : ℝ) < restEnergyRatio ∧ restEnergyRatio < 1836.152673412075 := by
  obtain ⟨h1, h2⟩ := transmissionLog_enclosure
  obtain ⟨h3, h4⟩ := level_enclosure
  have e1 : (0.1527151219790 : ℝ) = 1527151219790 / 10000000000000 := by norm_num
  have e2 : (0.1527151219791 : ℝ) = 1527151219791 / 10000000000000 := by norm_num
  have e3 : (-4.17099052567125e-5 : ℝ) = -417099052567125 / 10000000000000000000 := by norm_num
  have e4 : (-4.17099052567124e-5 : ℝ) = -417099052567124 / 10000000000000000000 := by norm_num
  have e5 : (1836.152673412073 : ℝ) = 1836152673412073 / 1000000000000 := by norm_num
  have e6 : (1836.152673412075 : ℝ) = 1836152673412075 / 1000000000000 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  unfold restEnergyRatio
  rw [e5, e6]
  constructor <;> linarith

end ClosedDescription.RestEnergy
