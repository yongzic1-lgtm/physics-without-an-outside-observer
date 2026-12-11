import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.History.Recurrence

/-!
# What the two ends of a return register is the four strengths

Two systems at rest meet through a return in one of four markings (`d = 0, 1, 2, 3`: none, one, two or the
three other lines set apart). The two ends of the return register a weight
`π_d = s_d · Tr[Π_d (T_d ⊗ T_d)] · c_d` (`EndpointWeights`), and the law between the two systems has a
strength `g_d`, the one form at pieces derived on the walk and on the pair (`Recurrence`). The two are one
thing:

* **the same tests**: the effect of equal labels of the strengths is `Π₊ = Σ_p |pp⟩⟨pp|` of the two ends,
  that of unequal labels is `Π₋ = 1 - Π₊`, and every pair of effects that tests equal and unequal labels is
  these two (`equalLabels_eq_plusEffect`, `unequalLabels_eq_compl`, `labelTest_eq`); the endpoint trace of
  the strengths is `Tr[Π (T ⊗ T)]` with the unresolved end `T = (a/n) 1` (`endpointTrace_eq_trace`); so the
  one form is the registered weight to the power `1/k` (`sectorStrength_eq_registeredWeight`);
* **the same counted things**: the retained turns, the turns that start outside the recorded arrivals and
  the first steps are one set of `296` (`retained_same`); the `60` marked turns along `h` are the
  transitions that `R₂` leaves unchanged, the `296` those that `R₃` leaves unchanged (`marked_same`); the
  four shares are what is found on the transitions, once where one record is found, squared where two
  independent records are found (`share_eq_found`, `share_eq_records`);
* **the four**: `π₀ = g₀` with `a₀ = e^ℓ` (what passes of the whole frame), `π₁ = g₁` with `c₁ = W` (the
  norm of one step), `π₂ = g₂` with `c₂ = [M⁻¹]₁₁` (the source's own history), `π₃ = g₃²`
  (`weightZero_registered` to `weightThree_registered`): `g_d = π_d` for `d ≤ 2` and `g₃ = π₃^{1/2} = k`
  (`strengthThree_eq_sqrt`, `strengthThree_eq_kOct`); the four together (`strengths_registered`), and at the
  derived pieces themselves (`registered_derivedPieces`).

Thing: the two ends of a return in each of the four markings, and two systems at rest.
Unknown: the strength of each of the four laws as the weight that the two ends register.
Uses: `EndpointWeights.weightZero` to `EndpointWeights.weightThree` with `EndpointWeights.weightZero_eq` to `EndpointWeights.weightThree_eq`; `EndpointWeights.registeredWeight`, `EndpointWeights.share`, `EndpointWeights.share_counts`, `EndpointWeights.plusEffect`, `EndpointWeights.uniformEnd`, `EndpointWeights.LabelTest` with `EndpointWeights.LabelTest.plus_eq` and `EndpointWeights.LabelTest.minus_eq`, `EndpointWeights.unchangedTurns`, `EndpointWeights.Retained`, `EndpointWeights.card_retained`, `EndpointWeights.kOct`, `EndpointWeights.strengthThree_eq_k`; `Recurrence.strengths_one_form`, `Recurrence.SectorPieces`, `Recurrence.derivedPieces`, `Recurrence.strengthTwo_derived`, `Recurrence.exp_meanLogTransmission`, `Recurrence.meanLogTransmission`, `Recurrence.historyMatrix`, `Recurrence.roundTrip`, `Recurrence.historyLength`, `Recurrence.sectorStrength_eq_endpointTrace`, `Recurrence.equalLabels`, `Recurrence.unequalLabels`, `Recurrence.endState`, `Recurrence.endpointTrace`, `Recurrence.Retained`, `Recurrence.retainedTurns`, `Recurrence.markedTurns`, `Recurrence.retainedTurns_counts`, `Recurrence.card_retainedTurns`, `Recurrence.junction_values`, `Recurrence.labelFractions`; `Strengths.sectorStrength` with `Strengths.sectorStrength_false_one` and `Strengths.sectorStrength_true_one`, `Strengths.strengthZero` to `Strengths.strengthThree`, `Strengths.framePassage`, `Strengths.stepNorm`, `Strengths.strengthOne_eq`, `Strengths.strengthThree_eq`, `Strengths.strengthThree_sq`; `RestEnergy.Turn`, `RestEnergy.sourceArrivals`, `RestEnergy.sourceArrivals_eq_compl`, `RestEnergy.card_turn`; `Problem.FirstSteps.K`, `Problem.FirstSteps.firstSteps`, `Problem.FirstSteps.P12a_counts`; `Problem.Graph.Flag`, `Problem.Graph.vEmpty`, `Problem.Graph.B` (the occupation before return).
Gives: `weightZero_registered` to `weightThree_registered`, `strengths_registered`, `registered_derivedPieces`; `strengthThree_eq_sqrt`, `strengthThree_eq_kOct`; `sectorStrength_eq_registeredWeight`, `registeredWeight_eq_endpointTrace`; `equalLabels_eq_plusEffect`, `unequalLabels_eq_compl`, `labelTest_eq`, `endpointTrace_eq_trace`; `retained_same`, `marked_same`, `share_eq_found`, `share_eq_records`.
-/

namespace ClosedDescription.RegisteredStrengths

open Problem.Graph
open scoped Kronecker

/-! ## The same tests -/

/-- **The test of equal labels is the same**: `Π₊ = Σ_p |pp⟩⟨pp|`. -/
theorem equalLabels_eq_plusEffect (n : ℕ) : Recurrence.equalLabels n = EndpointWeights.plusEffect n ℝ :=
  rfl

/-- **The test of unequal labels is its complement**: `Π₋ = 1 - Π₊`. -/
theorem unequalLabels_eq_compl (n : ℕ) :
    Recurrence.unequalLabels n = 1 - EndpointWeights.plusEffect n ℝ :=
  rfl

/-- The unresolved end with the return modulus `a` among `n` labels alike, `T = (a/n) 1`, is the same. -/
theorem endState_eq_uniformEnd (n : ℕ) (a : ℝ) :
    Recurrence.endState n a = EndpointWeights.uniformEnd n a :=
  rfl

/-- **The endpoint trace is `Tr[Π (T ⊗ T)]`** with `T = (a/n) 1` the unresolved end. -/
theorem endpointTrace_eq_trace (n : ℕ) (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a : ℝ) :
    Recurrence.endpointTrace n P a =
      Matrix.trace (P * (EndpointWeights.uniformEnd n a ⊗ₖ EndpointWeights.uniformEnd n a)) :=
  rfl

/-- **The forced effects are the tests of the strengths**: whatever positive effects, adding up to one,
test equal and unequal labels at the two ends, they are `Π₊` and `Π₋` of the strengths, read as complex
matrices. -/
theorem labelTest_eq (n : ℕ) (T : EndpointWeights.LabelTest n) :
    T.plus = (Recurrence.equalLabels n).map Complex.ofReal ∧
      T.minus = (Recurrence.unequalLabels n).map Complex.ofReal := by
  rw [T.plus_eq, T.minus_eq]
  constructor
  · ext p q
    simp only [Matrix.map_apply, EndpointWeights.plusEffect, Recurrence.equalLabels, Matrix.diagonal_apply]
    split_ifs <;> simp
  · ext p q
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, EndpointWeights.plusEffect,
      Recurrence.unequalLabels, Recurrence.equalLabels, Matrix.diagonal_apply]
    split_ifs <;> simp

/-! ## The registered weight and the one form -/

/-- **The registered weight is the share, the endpoint trace and the recurrence factor**:
`π = s · Tr[Π (T ⊗ T)] · c`. -/
theorem registeredWeight_eq_endpointTrace (s : ℝ) (n : ℕ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a c : ℝ) :
    EndpointWeights.registeredWeight s n E a c = s * Recurrence.endpointTrace n E a * c :=
  rfl

/-- **The one form of the four strengths is the registered weight**: `g = π^{1/k}`, with the share `t` of
one record found once, or `t²` of two independent records, the test `Π` among `n` labels alike, the return
modulus `a` and the recurrence factor `c`. -/
theorem sectorStrength_eq_registeredWeight (t a c : ℝ) (once : Bool) (k n : ℕ)
    (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    Strengths.sectorStrength t a (P.trace / (n : ℝ) ^ 2) c once k =
      EndpointWeights.registeredWeight (if once then t else t ^ 2) n P a c ^ (1 / (k : ℝ)) := by
  rw [Recurrence.sectorStrength_eq_endpointTrace, registeredWeight_eq_endpointTrace]
  congr 1
  ring

/-! ## The same counted things -/

/-- A turn is retained exactly when it starts outside the six recorded arrivals. -/
theorem mem_retainedTurns (h : Fin 5) (τ : RestEnergy.Turn) :
    τ ∈ Recurrence.retainedTurns h ↔ τ.1.1 ∉ RestEnergy.sourceArrivals h := by
  rw [Recurrence.retainedTurns, Finset.mem_filter, RestEnergy.sourceArrivals, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact Iff.rfl

/-- The arrivals kept for the first steps are the arrivals outside the six recorded ones. -/
theorem mem_K_iff (h : Fin 5) (x : Flag) :
    x ∈ Problem.FirstSteps.K h ↔ x ∉ RestEnergy.sourceArrivals h := by
  rw [RestEnergy.sourceArrivals_eq_compl, Finset.mem_compl, not_not]

/-- The retained turns are the turns of the type `EndpointWeights.Retained h`. -/
theorem retainedTurns_eq_map (h : Fin 5) :
    (Finset.univ : Finset (EndpointWeights.Retained h)).map (Function.Embedding.subtype _) =
      Recurrence.retainedTurns h := by
  ext τ
  simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_retainedTurns]
  constructor
  · rintro ⟨σ, rfl⟩
    exact σ.2
  · intro hτ
    exact ⟨⟨τ, hτ⟩, rfl⟩

/-- The retained turns, read as pairs (an arrival and the next line), are the first steps. -/
theorem retainedTurns_map_eq_firstSteps (h : Fin 5) :
    (Recurrence.retainedTurns h).map (Function.Embedding.subtype _) = Problem.FirstSteps.firstSteps h := by
  ext q
  simp only [Finset.mem_map, mem_retainedTurns, Problem.FirstSteps.firstSteps, Finset.mem_filter,
    Finset.mem_product, mem_K_iff, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨hτ, τ.2⟩
  · rintro ⟨hK, hq⟩
    exact ⟨⟨q, hq⟩, hK, rfl⟩

/-- **One set of `296` turns**: the retained turns of the strengths, the turns that start outside the
recorded arrivals (`EndpointWeights.Retained h`) and the first steps, in the forms their types allow. -/
theorem retained_same (h : Fin 5) :
    (Finset.univ : Finset (EndpointWeights.Retained h)).map (Function.Embedding.subtype _) =
        Recurrence.retainedTurns h ∧
      (Recurrence.retainedTurns h).map (Function.Embedding.subtype _) = Problem.FirstSteps.firstSteps h ∧
      (Recurrence.retainedTurns h).card = 296 ∧ Fintype.card (EndpointWeights.Retained h) = 296 ∧
      (Problem.FirstSteps.firstSteps h).card = 296 :=
  ⟨retainedTurns_eq_map h, retainedTurns_map_eq_firstSteps h, Recurrence.card_retainedTurns h,
    EndpointWeights.card_retained h, (Problem.FirstSteps.P12a_counts h).2.1⟩

/-- **The marked turns are the transitions left unchanged**: the `60` retained turns along `h` are those
that `R₂` leaves unchanged, and all `296` retained turns those that `R₃` leaves unchanged. -/
theorem marked_same (h : Fin 5) :
    (Recurrence.markedTurns h).map (Function.Embedding.subtype _) = EndpointWeights.unchangedTurns h 2 ∧
      (Recurrence.retainedTurns h).map (Function.Embedding.subtype _) =
        EndpointWeights.unchangedTurns h 3 := by
  refine ⟨?_, ?_⟩
  · ext q
    simp only [Finset.mem_map, Recurrence.markedTurns, Finset.mem_filter, mem_retainedTurns,
      EndpointWeights.unchangedTurns, ← retainedTurns_map_eq_firstSteps]
    constructor
    · rintro ⟨τ, ⟨hτ, hh⟩, rfl⟩
      exact ⟨⟨τ, hτ, rfl⟩, Or.inr ⟨by decide, hh⟩⟩
    · rintro ⟨⟨τ, hτ, rfl⟩, hq⟩
      refine ⟨τ, ⟨hτ, ?_⟩, rfl⟩
      rcases hq with hq | ⟨-, hq⟩
      · exact absurd hq (by decide)
      · exact hq
  · rw [retainedTurns_map_eq_firstSteps, EndpointWeights.unchangedTurns,
      Finset.filter_true_of_mem (fun q _ => Or.inl rfl)]

/-- **The four shares are what is found on the transitions**: `s₀ = 320/320`, `s₁ = (1/296)²` (two
independent records, each found once among the retained turns), `s₂ = 60/296`, `s₃ = 296/296`, counted on
the same sets. -/
theorem share_eq_found (e : ZMod 2) (h : Fin 5) (m : Flag → ℝ) :
    EndpointWeights.share 0 = (Recurrence.derivedPieces e h m 0).found ∧
      EndpointWeights.share 1 = (Recurrence.derivedPieces e h m 1).found ^ 2 ∧
      EndpointWeights.share 2 = (Recurrence.derivedPieces e h m 2).found ∧
      EndpointWeights.share 3 = (Recurrence.derivedPieces e h m 3).found := by
  obtain ⟨s3, s2, s1, s0⟩ := EndpointWeights.share_counts h
  obtain ⟨m2, m3⟩ := marked_same h
  have r := retainedTurns_map_eq_firstSteps h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show EndpointWeights.share 0 = (Fintype.card RestEnergy.Turn : ℝ) / Fintype.card RestEnergy.Turn
    rw [s0, RestEnergy.card_turn]
    norm_num
  · show EndpointWeights.share 1 = (1 / ((Recurrence.retainedTurns h).card : ℝ)) ^ 2
    rw [s1, ← r]
    simp only [Finset.card_map]
  · show EndpointWeights.share 2 =
      ((Recurrence.markedTurns h).card : ℝ) / (Recurrence.retainedTurns h).card
    rw [s2, ← m2, ← r]
    simp only [Finset.card_map]
  · show EndpointWeights.share 3 =
      ((Recurrence.retainedTurns h).card : ℝ) / (Recurrence.retainedTurns h).card
    rw [s3, ← m3, ← r]
    simp only [Finset.card_map]

/-- **The share is the found argument once, its square for two independent records**, in every sector. -/
theorem share_eq_records (e : ZMod 2) (h : Fin 5) (m : Flag → ℝ) (d : Fin 4) :
    EndpointWeights.share d =
      if (Recurrence.derivedPieces e h m d).once then (Recurrence.derivedPieces e h m d).found
      else (Recurrence.derivedPieces e h m d).found ^ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := share_eq_found e h m
  have f0 : (Recurrence.derivedPieces e h m 0).found = 1 := by
    show (Fintype.card RestEnergy.Turn : ℝ) / Fintype.card RestEnergy.Turn = 1
    rw [RestEnergy.card_turn]
    norm_num
  fin_cases d
  · show EndpointWeights.share 0 = (Recurrence.derivedPieces e h m 0).found ^ 2
    rw [s0, f0, one_pow]
  · exact s1
  · exact s2
  · exact s3

/-! ## The four -/

/-- **`π₀ = g₀`**: what the two ends register with no line set apart, with `a₀ = e^ℓ` (what passes of the
whole frame) and no recurrence factor, is the strength of the first law. -/
theorem weightZero_registered (h : Fin 5) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    EndpointWeights.weightZero (Real.exp (Recurrence.meanLogTransmission h m)) 1 = Strengths.strengthZero := by
  rw [EndpointWeights.weightZero_eq, Recurrence.exp_meanLogTransmission h m hY hE, Strengths.strengthZero,
    Strengths.sectorStrength_false_one]
  ring

/-- **`π₁ = g₁`**: with the norm of one step `W` as the recurrence factor. -/
theorem weightOne_registered : EndpointWeights.weightOne Strengths.stepNorm = Strengths.strengthOne := by
  rw [EndpointWeights.weightOne_eq, Strengths.strengthOne_eq]
  ring

/-- **`π₂ = g₂`**: with the source's own history `[M⁻¹]₁₁ = D/(D - b²)` as the recurrence factor. -/
theorem weightTwo_registered (e : ZMod 2) :
    EndpointWeights.weightTwo
        ((Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0) =
      Strengths.strengthTwo e := by
  rw [Recurrence.strengthTwo_derived e 0, Strengths.sectorStrength_true_one, EndpointWeights.weightTwo_eq,
    (Recurrence.retainedTurns_counts 0).2.1, Recurrence.card_retainedTurns, Recurrence.junction_values.2.1,
    Recurrence.labelFractions.2.2.1]
  push_cast
  ring

/-- **`π₃ = g₃²`**: where the law holds the amplitude, the two ends register its square. -/
theorem weightThree_registered : EndpointWeights.weightThree 1 = Strengths.strengthThree ^ 2 := by
  rw [EndpointWeights.weightThree_eq, Strengths.strengthThree_sq]
  norm_num

/-- **`g₃ = π₃^{1/2}`.** -/
theorem strengthThree_eq_sqrt : Strengths.strengthThree = Real.sqrt (EndpointWeights.weightThree 1) := by
  rw [EndpointWeights.weightThree_eq, Strengths.strengthThree_eq, mul_one]

/-- **`g₃ = k`**, the coefficient of the return of the colour pairing. -/
theorem strengthThree_eq_kOct : Strengths.strengthThree = EndpointWeights.kOct := by
  rw [strengthThree_eq_sqrt, EndpointWeights.strengthThree_eq_k]

/-! ## The four together -/

/-- **What the two ends of a return register is the four strengths**: `g_d = π_d` for `d ≤ 2` and
`π₃ = g₃²`, each weight at the pieces derived for its sector. -/
theorem strengths_registered (e : ZMod 2) (h : Fin 5) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    EndpointWeights.weightZero (Real.exp (Recurrence.meanLogTransmission h m)) 1 = Strengths.strengthZero ∧
      EndpointWeights.weightOne Strengths.stepNorm = Strengths.strengthOne ∧
      EndpointWeights.weightTwo
          ((Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0) =
        Strengths.strengthTwo e ∧
      EndpointWeights.weightThree 1 = Strengths.strengthThree ^ 2 :=
  ⟨weightZero_registered h m hY hE, weightOne_registered, weightTwo_registered e, weightThree_registered⟩

/-- **At the derived pieces themselves**: the weight that the two ends register, with what stays and the
history of each sector as derived, is the strength of that sector to the power `k` of its law. -/
theorem registered_derivedPieces (e : ZMod 2) (h : Fin 5) (m : Flag → ℝ)
    (hY : ∀ x : Flag, x.1 = vEmpty → m x = 1 / 5)
    (hE : ∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) :
    EndpointWeights.weightZero (Recurrence.derivedPieces e h m 0).stays
        (Recurrence.derivedPieces e h m 0).history = (Recurrence.derivedPieces e h m 0).strength ∧
      EndpointWeights.weightOne (Recurrence.derivedPieces e h m 1).history =
        (Recurrence.derivedPieces e h m 1).strength ∧
      EndpointWeights.weightTwo (Recurrence.derivedPieces e h m 2).history =
        (Recurrence.derivedPieces e h m 2).strength ∧
      EndpointWeights.weightThree (Recurrence.derivedPieces e h m 3).history =
        (Recurrence.derivedPieces e h m 3).strength ^ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := Recurrence.strengths_one_form e h m hY hE
  rw [← s0, ← s1, ← s2, ← s3]
  exact strengths_registered e h m hY hE

end ClosedDescription.RegisteredStrengths
