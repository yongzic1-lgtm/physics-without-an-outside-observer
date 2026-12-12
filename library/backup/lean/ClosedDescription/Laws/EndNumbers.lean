import Mathlib
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.Laws.Transport.Colour
import ClosedDescription.Ends.Reference
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Strengths
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.TwoDetectors
import ClosedDescription.Ends.DetectionRecords
import ClosedDescription.Turns.WalkNumbers

/-!
# The numbers of the ends, tied to what derives them

The definitions of the two ends of a return and of the pieces of the four strengths write numbers into their
bodies: the coefficient `k = 1/(3√8)` of the return of the colour pairing, the factor `12/13` of the six marks
and of the stop, the amplitude `1/24` of the endpoint on the eight labels, the numbers `296`, `60`, `9/250` and
the history of the inverse of the second strength, and the moduli and the label fractions of the table of the
pieces. The library derives each of these numbers elsewhere. This file proves, for each such definition, that
it equals its own body with the constructed quantity written in the place of the number. A different number in
the body would make the equation false.

* **The solution.** One phase `δ` that gives the weight `9/250` at `(m₂, n₂)` and `1/72` at `(m₃, n₃)`, with
  `2 ≤ m ≤ 5` and `1 ≤ n ≤ 16`, is `π` up to its period, and `(m₂, n₂) = (5, 10)`, `(m₃, n₃) = (3, 8)`
  (`EndpointWeights.joint_solution`); the return moduli are `a(1) = 1`, `a(m₂) = 3/5`, `a(m₃) = 1/3`
  (`solution_values`). The written `|1 - 2/m|` is the return modulus at `π` (`retModulus_pi`).
* **The three-line end.** `k` is what stays at a junction of three lines over the square root of the number
  of states of the three-line end: `k = a(m₃)/√n₃` (`kOct_eq_solution`; in the form of the body,
  `kOct_eq_body`), and `k = ‖J_ii‖/√n₃` for the junction `J` of a frame on any three lines
  (`kOct_eq_junction`).
* **The marks and the stop.** The first returns from an arrival at the origin that never step directly
  between two two-line outcomes have the probability `s = Σₙ cfCount(n)/4ⁿ = 1/13`
  (`EndpointWeights.hasSum_crossingFree`); the stop is `√(1 - s)` and a mark `√(1 - s) k`
  (`Lstop_eq_crossingFree`, `La_eq_crossingFree`); the square of a mark is `s` over the number of the
  arrivals of the reference of a turn (`sq_La_eq_reference`).
* **The endpoint on the eight labels.** `D = (a(m₃)/n₃) 1` (`endpointD_eq_solution`): the uniform end
  `(a/n) 1` of the three-line end, read over the complex numbers on its `n₃ = 8` labels
  (`endpointD_eq_uniformEnd`).
* **The inverse of the second strength.** `296/60` is the number of the transitions that start outside the
  reference of a turn over the number of those of them along its line; `1/(9/250)` is the number of the
  two-line outcomes over the square of what stays at the junction of the five lines; the last factor is one
  minus the weight of one recurrence (`inverseStrength_eq_counts`).
* **The table of the pieces.** At every solution the moduli `|1 - 2/1|`, `|1 - 2/5|`, `|1 - 2/3|` are
  `a(1)`, `a(m₂)`, `a(m₃)`, and the label fractions at `10`, `10`, `8` are those at `n₂`, `n₂`, `n₃`
  (`derivedPieces_eq_solution`).

All of it in one statement: `ends_tied`.

Thing: the numbers written into the definitions of the ends of a return and of the pieces of the strengths.
Unknown: none; each number is tied to the quantity that derives it.
Uses: `EndpointWeights.joint_solution`, `EndpointWeights.retProb`, `EndpointWeights.retModulus`, `EndpointWeights.retModulus_values`, `EndpointWeights.retAmp_pi`, `TwoDetectors.retModulus_add_two_pi`; `EndpointWeights.kOct`, `EndpointWeights.kOct_sq`, `Step.junction`, `WalkNumbers.norm_junction_three_self`; `EndpointWeights.Lstop`, `EndpointWeights.La`, `EndpointWeights.cfCount`, `EndpointWeights.hasSum_crossingFree`, `Reference.reference`, `Reference.card_reference`; `Transport.endpointD`, `EndpointWeights.uniformEnd`; `RepeatedReturns.inverseStrength`, `DetectionRecords.outside`, `DetectionRecords.outsideAlong`, `DetectionRecords.card_outside`, `DetectionRecords.card_outsideAlong`, `DetectionRecords.card_vtx_two`, `WalkNumbers.norm_junction_five_self`, `Recurrence.recurrenceWeight`, `Recurrence.recurrenceWeight_eq`, `Recurrence.historyLength`; `Recurrence.derivedPieces`, `Recurrence.SectorPieces`, `Recurrence.equalLabels`, `Recurrence.unequalLabels`, `Recurrence.junction_values`; Mathlib (`HasSum.tsum_eq`, `Real.sq_sqrt`, `Complex.norm_real`, `Matrix.reindex`, `finCongr`).
Gives: `solution_values`, `retModulus_pi`; `kOct_eq_solution`, `kOct_eq_body`, `kOct_eq_junction`; `Lstop_eq_crossingFree`, `La_eq_crossingFree`, `sq_La_eq_reference`; `endpointD_eq_solution`, `endpointD_eq_uniformEnd`; `inverseStrength_eq_counts`; `derivedPieces_eq_solution`; `ends_tied`.
-/

namespace ClosedDescription.EndNumbers

/-! ## The solution of the two equalities -/

/-- **The values at a solution.** At every solution of the two equalities (one phase; the numbers of lines and
of states unknown within their ranges) the return moduli are `a(1) = 1`, `a(m₂) = 3/5`, `a(m₃) = 1/3`, and the
numbers are `m₂ = 5`, `n₂ = 10`, `m₃ = 3`, `n₃ = 8`. -/
theorem solution_values (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) :
    EndpointWeights.retModulus 1 δ = 1 ∧ EndpointWeights.retModulus m2 δ = 3 / 5 ∧
      EndpointWeights.retModulus m3 δ = 1 / 3 ∧ m2 = 5 ∧ n2 = 10 ∧ m3 = 3 ∧ n3 = 8 := by
  obtain ⟨⟨k, hk⟩, h52, h38⟩ := EndpointWeights.joint_solution δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  simp only [Prod.mk.injEq] at h52 h38
  obtain ⟨rfl, rfl⟩ := h52
  obtain ⟨rfl, rfl⟩ := h38
  subst hk
  obtain ⟨a1, a5, a3⟩ := EndpointWeights.retModulus_values
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · rw [TwoDetectors.retModulus_add_two_pi, a1]
  · rw [TwoDetectors.retModulus_add_two_pi, a5]
  · rw [TwoDetectors.retModulus_add_two_pi, a3]

/-- **The written `|1 - 2/m|` is the return modulus at `π`**: at the phase `π` the return amplitude at a
junction of `m` lines is the real number `1 - 2/m` (`EndpointWeights.retAmp_pi`), and `a(1) = 1 = |1 - 2|`. -/
theorem retModulus_pi (m : ℕ) (hm : 1 ≤ m) :
    EndpointWeights.retModulus m Real.pi = |1 - 2 / (m : ℝ)| := by
  by_cases h1 : m = 1
  · subst h1
    rw [EndpointWeights.retModulus_values.1]
    norm_num
  · rw [EndpointWeights.retModulus, ite_eq_right h1, EndpointWeights.retAmp_pi m hm]
    have e : (1 - 2 / (m : ℂ)) = ((1 - 2 / (m : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]

/-! ## The three-line end: `k = 1/(3√8)` -/

/-- **`k = a(m₃)/√n₃`**: at every solution, what stays at a junction of three lines over the square root of
the number of states of the three-line end, in the place of the written `3` and `8` of `k = 1/(3√8)`. -/
theorem kOct_eq_solution (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) :
    EndpointWeights.kOct = EndpointWeights.retModulus m3 δ / Real.sqrt n3 := by
  obtain ⟨-, -, a3, -, -, -, h8⟩ := solution_values δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  rw [a3, h8, EndpointWeights.kOct, div_div]
  norm_num

/-- The same in the form of the body `1/(3 · √8)`: the inverse of the return modulus `a(m₃)` in the place of
`3`, the number of states `n₃` in the place of `8`. -/
theorem kOct_eq_body (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) :
    EndpointWeights.kOct = 1 / ((EndpointWeights.retModulus m3 δ)⁻¹ * Real.sqrt n3) := by
  obtain ⟨-, -, a3, -, -, -, h8⟩ := solution_values δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  rw [a3, h8, EndpointWeights.kOct]
  norm_num

/-- **`k = ‖J_ii‖/√n₃`**: at every solution and for the junction `J` of a frame of a pair on any three lines
with an unchanged direction, the modulus of its diagonal entry (what stays) over the square root of the number
of states of the three-line end. -/
theorem kOct_eq_junction (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) {Ω : PairState 4}
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3) {u : Fin 5 → ℝ}
    (hu0 : ∀ t, t ∉ M → u t = 0) (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ M u)
    (i : Fin M.card) :
    EndpointWeights.kOct = ‖Step.junction Ω hγ M u hu1 i i‖ / Real.sqrt n3 := by
  obtain ⟨-, -, a3, -, -, -, -⟩ := solution_values δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  rw [WalkNumbers.norm_junction_three_self hrec hmin hγ hM hu0 hu1 hU i, ← a3]
  exact kOct_eq_solution δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3

/-! ## The marks and the stop: `12/13` -/

/-- **The stop**: one minus the probability of the crossing-free first returns from an arrival at the origin,
in the place of the written `12/13`. -/
theorem Lstop_eq_crossingFree (x : Problem.Graph.Flag) (hx : x.1 = Problem.Graph.vEmpty) :
    EndpointWeights.Lstop =
      ((Real.sqrt (1 - ∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) : ℝ) : ℂ) •
        (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  rw [(EndpointWeights.hasSum_crossingFree x hx).tsum_eq, show (1 : ℝ) - 1 / 13 = 12 / 13 by norm_num]
  rfl

/-- **A mark**: the same in the place of the written `12/13` of `L_a = √(12/13) k`. -/
theorem La_eq_crossingFree (x : Problem.Graph.Flag) (hx : x.1 = Problem.Graph.vEmpty) :
    EndpointWeights.La =
      ((Real.sqrt (1 - ∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) * EndpointWeights.kOct : ℝ) :
          ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  rw [(EndpointWeights.hasSum_crossingFree x hx).tsum_eq, show (1 : ℝ) - 1 / 13 = 12 / 13 by norm_num]
  rfl

/-- **The square of a mark is the crossing-free probability over the arrivals of the reference**:
`(√(1 - s) k)² = s/|reference e|` for every turn `e`, with `s = 1/13` and six arrivals. -/
theorem sq_La_eq_reference (x : Problem.Graph.Flag) (hx : x.1 = Problem.Graph.vEmpty)
    (e : RestEnergy.Turn) :
    (Real.sqrt (1 - ∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) * EndpointWeights.kOct) ^ 2 =
      (∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) / (Reference.reference e).card := by
  rw [(EndpointWeights.hasSum_crossingFree x hx).tsum_eq, Reference.card_reference, mul_pow,
    Real.sq_sqrt (by norm_num), EndpointWeights.kOct_sq]
  norm_num

/-! ## The endpoint on the eight labels: `1/24` -/

/-- **`D = (a(m₃)/n₃) 1`**: at every solution, the return modulus over the number of states of the three-line
end in the place of the written `1/24` of `ClosedDescription.Transport.endpointD`. -/
theorem endpointD_eq_solution (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) :
    Transport.endpointD =
      ((EndpointWeights.retModulus m3 δ / n3 : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  obtain ⟨-, -, a3, -, -, -, h8⟩ := solution_values δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  rw [a3, h8, Transport.endpointD]
  congr 1
  push_cast
  norm_num

/-- **`D` is the uniform end of the three-line end**: at every solution `n₃ = 8`, and with the `n₃` labels of
the uniform end `(a(m₃)/n₃) 1` taken as the eight labels, the uniform end read over the complex numbers is
`D`. -/
theorem endpointD_eq_uniformEnd (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) :
    ∃ h : n3 = 8, Transport.endpointD =
      Matrix.reindex (finCongr h) (finCongr h)
        ((EndpointWeights.uniformEnd n3 (EndpointWeights.retModulus m3 δ)).map Complex.ofReal) := by
  obtain ⟨-, -, a3, -, -, -, h8⟩ := solution_values δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  subst h8
  refine ⟨rfl, ?_⟩
  rw [a3]
  ext i j
  simp only [Transport.endpointD, EndpointWeights.uniformEnd, finCongr_refl, Matrix.reindex_refl_refl,
    Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> norm_num

/-! ## The inverse of the second strength -/

/-- **The inverse of the second strength from counts, a junction and one recurrence**: the transitions that
start outside the reference of a turn over those of them along its line in the place of `296/60`; the
two-line outcomes over the square of what stays at the junction of the five lines in the place of
`1/(9/250)`; one minus the weight of one recurrence in the place of `1 - νH/(1 + 296 + 𝒩)`. -/
theorem inverseStrength_eq_counts {Ω : PairState 4} (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1)
    (hU : Step.UnchangedOn γ Finset.univ u) (i : Fin (Finset.univ : Finset (Fin 5)).card)
    (e₀ : RestEnergy.Turn) (e : ZMod 2) :
    RepeatedReturns.inverseStrength e =
      ((DetectionRecords.outside e₀).card : ℝ) / (DetectionRecords.outsideAlong e₀).card *
        (((Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card : ℝ) /
          ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2) *
        (1 - Recurrence.recurrenceWeight e) := by
  rw [DetectionRecords.card_outside, DetectionRecords.card_outsideAlong, DetectionRecords.card_vtx_two,
    WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU i, Recurrence.recurrenceWeight_eq,
    Recurrence.historyLength, RepeatedReturns.inverseStrength]
  congr 1
  norm_num

/-! ## The table of the pieces of the four strengths -/

/-- **The pieces at the numbers of the solution**: at every solution, the table of the pieces of the four
sectors with the return moduli `a(1)`, `a(m₂)`, `a(m₃)` in the place of the written `|1 - 2/1|`, `|1 - 2/5|`,
`|1 - 2/3|`, and the label fractions at `n₂`, `n₂`, `n₃` in the place of those at the written `10`, `10`, `8`;
every other piece as it stands. -/
theorem derivedPieces_eq_solution (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) (e : ZMod 2) (h : Fin 5)
    (m : Problem.Graph.Flag → ℝ) :
    Recurrence.derivedPieces e h m =
      (![⟨(Fintype.card RestEnergy.Turn : ℝ) / Fintype.card RestEnergy.Turn,
          Real.exp (Recurrence.meanLogTransmission h m),
          (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).trace / (1 : ℝ) ^ 2, 1, false, 1⟩,
        ⟨1 / ((Recurrence.retainedTurns h).card : ℝ), EndpointWeights.retModulus 1 δ,
          (Recurrence.unequalLabels n2).trace / (n2 : ℝ) ^ 2, Strengths.stepNorm, false, 1⟩,
        ⟨(((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).card : ℝ) /
            (Recurrence.retainedTurns h).card,
          EndpointWeights.retModulus m2 δ, (Recurrence.equalLabels n2).trace / (n2 : ℝ) ^ 2,
          (Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0, true, 1⟩,
        ⟨((Recurrence.retainedTurns h).card : ℝ) / (Recurrence.retainedTurns h).card,
          EndpointWeights.retModulus m3 δ, (Recurrence.equalLabels n3).trace / (n3 : ℝ) ^ 2, 1, true,
          2⟩] : Fin 4 → Recurrence.SectorPieces) := by
  obtain ⟨a1, a5, a3, -, h10, -, h8⟩ := solution_values δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  subst h10 h8
  obtain ⟨j1, j5, j3, -⟩ := Recurrence.junction_values
  rw [a1, a5, a3, Recurrence.derivedPieces, j1, j5, j3]
  simp only [Nat.cast_ofNat]

/-! ## All of it -/

/-- **The numbers of the ends, tied.** At every solution of the two equalities: `k = a(m₃)/√n₃`, and
`k = ‖J_ii‖/√n₃` on any three lines; the stop and a mark with `1 - s` in the place of `12/13`, and the square of
a mark `s/|reference|`; the endpoint `D = (a(m₃)/n₃) 1`, the uniform end on its `n₃ = 8` labels; the inverse of
the second strength from the counts, the junction of the five lines and one recurrence; the table of the pieces
at the numbers of the solution. -/
theorem ends_tied (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) :
    (EndpointWeights.kOct = EndpointWeights.retModulus m3 δ / Real.sqrt n3 ∧
      ∀ (Ω : PairState 4), Ω.Reciprocal → Ω.SmallestSharedMeasurement →
        ∀ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (M : Finset (Fin 5)),
          M.card = 3 → ∀ (u : Fin 5 → ℝ), (∀ t, t ∉ M → u t = 0) → ∀ (hu1 : ∑ t, u t ^ 2 = 1),
            Step.UnchangedOn γ M u → ∀ i : Fin M.card,
              EndpointWeights.kOct = ‖Step.junction Ω hγ M u hu1 i i‖ / Real.sqrt n3) ∧
    (∀ x : Problem.Graph.Flag, x.1 = Problem.Graph.vEmpty →
      EndpointWeights.Lstop =
          ((Real.sqrt (1 - ∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) : ℝ) : ℂ) •
            (1 : Matrix (Fin 8) (Fin 8) ℂ) ∧
        EndpointWeights.La =
          ((Real.sqrt (1 - ∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) *
              EndpointWeights.kOct : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) ∧
        ∀ e : RestEnergy.Turn,
          (Real.sqrt (1 - ∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) *
              EndpointWeights.kOct) ^ 2 =
            (∑' n : ℕ, (EndpointWeights.cfCount n x : ℝ) / 4 ^ n) / (Reference.reference e).card) ∧
    (Transport.endpointD =
        ((EndpointWeights.retModulus m3 δ / n3 : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) ∧
      ∃ h : n3 = 8, Transport.endpointD =
        Matrix.reindex (finCongr h) (finCongr h)
          ((EndpointWeights.uniformEnd n3 (EndpointWeights.retModulus m3 δ)).map Complex.ofReal)) ∧
    (∀ (Ω : PairState 4), Ω.Reciprocal → Ω.SmallestSharedMeasurement →
      ∀ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (u : Fin 5 → ℝ)
        (hu1 : ∑ t, u t ^ 2 = 1), Step.UnchangedOn γ Finset.univ u →
        ∀ (i : Fin (Finset.univ : Finset (Fin 5)).card) (e₀ : RestEnergy.Turn) (e : ZMod 2),
          RepeatedReturns.inverseStrength e =
            ((DetectionRecords.outside e₀).card : ℝ) / (DetectionRecords.outsideAlong e₀).card *
              (((Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card : ℝ) /
                ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2) *
              (1 - Recurrence.recurrenceWeight e)) ∧
    ∀ (e : ZMod 2) (h : Fin 5) (m : Problem.Graph.Flag → ℝ),
      Recurrence.derivedPieces e h m =
        (![⟨(Fintype.card RestEnergy.Turn : ℝ) / Fintype.card RestEnergy.Turn,
            Real.exp (Recurrence.meanLogTransmission h m),
            (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).trace / (1 : ℝ) ^ 2, 1, false, 1⟩,
          ⟨1 / ((Recurrence.retainedTurns h).card : ℝ), EndpointWeights.retModulus 1 δ,
            (Recurrence.unequalLabels n2).trace / (n2 : ℝ) ^ 2, Strengths.stepNorm, false, 1⟩,
          ⟨(((Recurrence.retainedTurns h).filter fun τ => τ.1.2 = h).card : ℝ) /
              (Recurrence.retainedTurns h).card,
            EndpointWeights.retModulus m2 δ, (Recurrence.equalLabels n2).trace / (n2 : ℝ) ^ 2,
            (Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0, true, 1⟩,
          ⟨((Recurrence.retainedTurns h).card : ℝ) / (Recurrence.retainedTurns h).card,
            EndpointWeights.retModulus m3 δ, (Recurrence.equalLabels n3).trace / (n3 : ℝ) ^ 2, 1, true,
            2⟩] : Fin 4 → Recurrence.SectorPieces) :=
  ⟨⟨kOct_eq_solution δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3,
      fun _ hrec hmin _ hγ _ hM _ hu0 hu1 hU i =>
        kOct_eq_junction δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3 hrec hmin hγ hM hu0 hu1 hU i⟩,
    fun x hx => ⟨Lstop_eq_crossingFree x hx, La_eq_crossingFree x hx, sq_La_eq_reference x hx⟩,
    ⟨endpointD_eq_solution δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3,
      endpointD_eq_uniformEnd δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3⟩,
    fun _ hrec hmin _ hγ _ hu1 hU i e₀ e => inverseStrength_eq_counts hrec hmin hγ hu1 hU i e₀ e,
    fun e h m => derivedPieces_eq_solution δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3 e h m⟩

end ClosedDescription.EndNumbers
