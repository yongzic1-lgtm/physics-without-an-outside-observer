import Mathlib
import ClosedDescription.Unit.SharedMeasurement
import ClosedDescription.Unit.Observables

/-!
# The pair is determined: every solution is the same description in other names

A law is determined by its constraints when two statements hold: the constraints have a solution, and
every two solutions are equivalent descriptions (`Description.Equivalent`: a translation in both
directions that keeps what follows what and the probability of every record).

For the pair of systems the constraints are reciprocity (which follows from the two assumptions,
`PairState.reciprocal_of_A2`) and the smallest shared measurement.

* A solution exists: `exists_smallest_shared_measurement` (`ClosedDescription.SharedMeasurement`).
* Every solution has four amplitudes, the uniform state of one system and antisymmetric coefficients:
  `PairState.four_amplitudes`.
* Every two solutions differ by one change of matched bases (`PairState.exists_change_of_basis`), and
  their descriptions are equivalent (`PairState.description_equivalent`).

So the statements proved for one solution hold for every solution, in its names.

Thing: a pair of systems, each the other's detector, in which every pure state has a binary shared test with both answers indivisible and one certain.
Unknown: the number of amplitudes and the pairing.
Uses: the three above (`Pairing`, `SharedMeasurement`, `Observables`).
Gives: `PairState.isPairing_of_solution`; `PairState.description_equivalent` (determined up to names).
-/

namespace ClosedDescription

open Matrix
open scoped ComplexOrder

namespace PairState

/-- Twice the matrix of coefficients of a solution is a pairing: unitary and antisymmetric. -/
theorem isPairing_of_solution (Ω : PairState 4) (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) : IsPairing ((2 : ℂ) • Ω.B) := by
  obtain ⟨-, hBB, hT⟩ := Ω.four_amplitudes hrec hmin
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have h2 : star (2 : ℂ) = 2 := star_ofNat 2
    calc (2 : ℂ) • Ω.B * ((2 : ℂ) • Ω.B)ᴴ = ((2 : ℂ) * star (2 : ℂ)) • (Ω.B * Ω.Bᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by
          rw [hBB, h2, smul_smul]
          norm_num
  · rw [Matrix.transpose_smul, hT, smul_neg]

/-- **Two solutions differ by one change of matched bases.** -/
theorem exists_change_of_basis (Ω Ω' : PairState 4)
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (hrec' : Ω'.Reciprocal) (hmin' : Ω'.SmallestSharedMeasurement) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 4) ℂ, Ω'.B = V * Ω.B * Vᵀ := by
  obtain ⟨U, hU, hJ⟩ := (isPairing_of_solution Ω hrec hmin).normal_form
  obtain ⟨U', hU', hJ'⟩ := (isPairing_of_solution Ω' hrec' hmin').normal_form
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hU'U' : U' * U'ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU'
  have hUT : Uᵀ * Uᴴᵀ = 1 := by
    rw [← Matrix.transpose_mul, hUU, Matrix.transpose_one]
  have hB : Ω.B = (1 / 2 : ℂ) • (U * standardPairing * Uᵀ) := by
    rw [← hJ, smul_smul]
    norm_num
  have hB' : Ω'.B = (1 / 2 : ℂ) • (U' * standardPairing * U'ᵀ) := by
    rw [← hJ', smul_smul]
    norm_num
  refine ⟨U' * Uᴴ, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc U' * Uᴴ * (U * U'ᴴ) = U' * (Uᴴ * U) * U'ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hU'U']
  · rw [hB', hB, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc U' * standardPairing * U'ᵀ
        = U' * (Uᴴ * U) * standardPairing * (Uᵀ * Uᴴᵀ) * U'ᵀ := by
          rw [hUU, hUT, Matrix.mul_one, Matrix.mul_one]
      _ = U' * Uᴴ * (U * standardPairing * Uᵀ) * (U' * Uᴴ)ᵀ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]

/-! ### A change of matched bases in the description of the pair -/

/-- The instrument `K` in matched bases changed by the unitary `V`: the matrices `V (K b) Vᴴ`. -/
noncomputable def _root_.ClosedDescription.Instrument.conj {n : ℕ} {O : Type} [Fintype O]
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (K : Instrument n O) :
    Instrument n O :=
  ⟨fun b => V * K.1 b * Vᴴ, by
    have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
    have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hV
    have hc : ∀ M : Matrix (Fin n) (Fin n) ℂ, Vᴴ * (V * M) = M := fun M => by
      rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have e : ∀ b, (V * K.1 b * Vᴴ)ᴴ * (V * K.1 b * Vᴴ) = V * ((K.1 b)ᴴ * K.1 b) * Vᴴ := by
      intro b
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hc]
    show ∑ b, (V * K.1 b * Vᴴ)ᴴ * (V * K.1 b * Vᴴ) = 1
    rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.sum_mul, ← Finset.mul_sum, K.2,
      Matrix.mul_one, hVV']⟩

theorem _root_.ClosedDescription.Instrument.conj_val {n : ℕ} {O : Type} [Fintype O]
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (K : Instrument n O)
    (b : O) : (Instrument.conj hV K).1 b = V * K.1 b * Vᴴ :=
  rfl

/-- After the change of matched bases, the ordered product of the operations of a participant is
`V K Vᴴ`. -/
theorem operationOf_translate {n : ℕ} {O : Type} [Fintype O] {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (p : Participant)
    (h : List (Participant × Instrument n O × O)) :
    operationOf p (Description.translate (fun x => [(Instrument.conj hV x.1, x.2)]) h) =
      V * operationOf p h * Vᴴ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  have hc : ∀ M : Matrix (Fin n) (Fin n) ℂ, Vᴴ * (V * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
  induction h with
  | nil =>
    show (1 : Matrix (Fin n) (Fin n) ℂ) = V * 1 * Vᴴ
    rw [Matrix.mul_one, hVV']
  | cons x t ih =>
    rw [Description.translate_cons]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, operationOf_cons,
      Instrument.conj_val, ih]
    split_ifs
    · simp only [Matrix.mul_assoc, hc]
    · simp only [Matrix.mul_one]

/-- After the change of matched bases, the matrix of coefficients after a record is `V A Vᵀ`. -/
theorem after_translate {n : ℕ} (Ω Ω' : PairState n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hB : Ω'.B = V * Ω.B * Vᵀ) {O : Type} [Fintype O]
    (h : List (Participant × Instrument n O × O)) :
    Ω'.after (Description.translate (fun x => [(Instrument.conj hV x.1, x.2)]) h) =
      V * Ω.after h * Vᵀ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have hc : ∀ M : Matrix (Fin n) (Fin n) ℂ, Vᴴ * (V * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hcT : ∀ M : Matrix (Fin n) (Fin n) ℂ, Vᵀ * (Vᴴᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hVV, Matrix.transpose_one, Matrix.one_mul]
  unfold PairState.after
  rw [operationOf_translate, operationOf_translate, hB]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, hc, hcT]

/-- A unitary change of matched bases keeps the norm of the state. -/
theorem trace_conj_unitary {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hVV : Vᴴ * V = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ((V * A * Vᵀ) * (V * A * Vᵀ)ᴴ).trace = (A * Aᴴ).trace := by
  have h1 : Vᵀ * Vᵀᴴ = 1 := by
    rw [transpose_conjTranspose_swap, ← Matrix.transpose_mul, hVV, Matrix.transpose_one]
  have hc : ∀ M : Matrix (Fin n) (Fin n) ℂ, Vᵀ * (Vᵀᴴ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  calc ((V * A * Vᵀ) * (V * A * Vᵀ)ᴴ).trace = (V * (A * Aᴴ * Vᴴ)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, hc]
    _ = (A * Aᴴ * Vᴴ * V).trace := Matrix.trace_mul_comm _ _
    _ = (A * Aᴴ).trace := by rw [Matrix.mul_assoc (A * Aᴴ), hVV, Matrix.mul_one]

/-- A change of matched bases, `B' = V B Vᵀ` with `V` unitary, is a change of names: the description of
the one pair reproduces that of the other, each setting `K` translated into `V K Vᴴ`. -/
theorem reproduces_of_change_of_basis {n : ℕ} (Ω Ω' : PairState n)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hB : Ω'.B = V * Ω.B * Vᵀ) (O : Type) [Fintype O] :
    (Ω'.description O).Reproduces (Ω.description O) := by
  refine ⟨fun x => [(Instrument.conj hV x.1, x.2)], fun h => ?_⟩
  show (Ω.after h * (Ω.after h)ᴴ).trace.re =
    (Ω'.after (Description.translate (fun x => [(Instrument.conj hV x.1, x.2)]) h) *
      (Ω'.after (Description.translate (fun x => [(Instrument.conj hV x.1, x.2)]) h))ᴴ).trace.re
  rw [after_translate Ω Ω' hV hB, trace_conj_unitary (Matrix.mem_unitaryGroup_iff'.1 hV)]

/-- **Uniqueness.** Two pairs that are reciprocal and have the smallest shared measurement have
equivalent descriptions, whatever the numbers of their amplitudes were supposed to be. -/
theorem description_equivalent {n n' : ℕ} (Ω : PairState n) (Ω' : PairState n')
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (hrec' : Ω'.Reciprocal) (hmin' : Ω'.SmallestSharedMeasurement) (O : Type) [Fintype O] :
    (Ω.description O).Equivalent (Ω'.description O) := by
  obtain ⟨rfl, -, -⟩ := Ω.four_amplitudes hrec hmin
  obtain ⟨rfl, -, -⟩ := Ω'.four_amplitudes hrec' hmin'
  obtain ⟨V, hV, hB⟩ := exists_change_of_basis Ω Ω' hrec hmin hrec' hmin'
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have hV' : Vᴴ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hVV
  have hcT : Vᵀ * Vᴴᵀ = 1 := by
    rw [← Matrix.transpose_mul, hVV, Matrix.transpose_one]
  have hB' : Ω.B = Vᴴ * Ω'.B * Vᴴᵀ := by
    rw [hB]
    calc Ω.B = (Vᴴ * V) * Ω.B * (Vᵀ * Vᴴᵀ) := by
          rw [hVV, hcT, Matrix.one_mul, Matrix.mul_one]
      _ = Vᴴ * (V * Ω.B * Vᵀ) * Vᴴᵀ := by simp only [Matrix.mul_assoc]
  exact ⟨reproduces_of_change_of_basis Ω Ω' hV hB O, reproduces_of_change_of_basis Ω' Ω hV' hB' O⟩

end PairState

end ClosedDescription
