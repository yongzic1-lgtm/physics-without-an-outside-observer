import Mathlib
import Problem.Graph
import Problem.System
import ClosedDescription.Unit.TwoDescriptions
import ClosedDescription.Unit.SharedRecords
import ClosedDescription.Ends.EndpointWeights.Labels
import ClosedDescription.Ends.EndpointWeights.Junction
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.EndStates
import ClosedDescription.Ends.Detection
import ClosedDescription.Ends.DetectionRecords

/-!
# The labels of the two ends, obtained separately; two records of one walk

The weight that the two ends of a return register is written with the product of the states of the two ends,
and that product follows from one hypothesis: the weight on the pairs of labels is kept by the renamings of
each end separately (`DetectionRecords.ends_const`, `DetectionRecords.ends_sums`). This chapter shows where
that hypothesis comes from, and what stands on the side of the path.

* **Two tests that anticommute.** For two sign tests `A`, `B` (`A² = B² = 1`, `AB = -BA`) the outcome projectors
  `P = (1 ± A)/2` obey `P² = P`, `P₊ + P₋ = 1` and `P Q P = P/2` (`anticommuting_tests`); they are hermitian for a
  hermitian test (`proj_conjTranspose`); for two tests that commute the last equality fails
  (`commuting_tests_fail`). Two lines of a frame are such tests, and their projectors are the readings of a line
  on one system (`frame_tests`).
* **Alternation.** With the two tests taken in alternation, `A` first, the operator `W` of a list of outcomes
  obeys `Wᴴ W = 2^{-|es|} P_A(ε)` (`word_weight`): every outcome after the first is uniform, whatever the state
  and whatever came before (`word_trace`), and the `2^k` lists add up to the first outcome (`word_trace_sum`).
* **The two ends.** At two ends, on every joint matrix of the pair, entangled or not, the weights of the two
  lists multiply (`two_ends_weight`, `two_ends_trace`). So the weight of a pair of labels is constant, the
  hypothesis of `DetectionRecords.ends_const` holds, and the sums over equal and over unequal labels are the two
  traces with the uniform end (`ends_const_met`; the eight labels at `k = 3`: `eight_labels`). A label kept
  jointly has the same marginals and other weights (`kept_jointly`).
* **Two records of one walk.** At the pole of the walk two records factorize,
  `(1 - 4u) 𝟙·K'(1 - uB)⁻¹K π → (𝟙·K'π)(𝟙·Kπ)` (`two_records`). The record of one destination from the layer
  of the two-line outcomes is the law of destinations (`one_layer`, `record_dest`); two such records give the
  product of the two laws (`two_records_dest`), `(3/50)²` at two lines (`two_records_two_lines`).
* **The matching, pair by pair.** The two ends (`a²/10²` for each ordered pair of labels) and the path
  (`d_y d_z`) agree on every ordered pair of two-line outcomes exactly when `a² = 9/25` (`matching_pairs`), that
  is `a = 3/5`, the return modulus of five lines (`matching_modulus`, `uniformEnd_kron_entry`); likewise on every
  function of the two labels (`matching_every`); on equal labels this is `a²/10 = 9/250`, the probability of the
  same outcome (`matching_same`), the hypothesis on five lines of `EndpointWeights.junction_phases`
  (`matching_junction`). With the incoming line kept: thirty arrivals of `1/50` each, the same condition, and the
  next line `1/4` on a line of the outcome and `1/6` off it (`arrivalWeight_two`, `card_kept_arrivals`,
  `matching_kept`, `next_line`).

All together: `separate_labels`.

* **A label among `n`, by repeating.** For `n` labels, `n` not a power of two (the ten labels of two marked
  lines), the first outcome is summed; then blocks of `k` outcomes are read, and a block that is not one of `n`
  specified strings is rejected and the next block is read (`blocks`). Summed over the first outcome, a list
  weighs `(1/2)^|es|` times the identity (`first_summed`); after `r` rejected blocks the accepted block weighs
  `(2^k - n)^r (1/2)^{k(r+1)}` times the identity (`length_blocks`, `rejected_blocks`, `rejected_trace`); summed
  over `r` this is `1/n` (`series_real`, `series_complex`, `series_full`). So each label has the effect `(1/n)`
  times the identity, whatever the state (`label_effect`); with no specified string nothing is accepted and the
  series does not converge (`label_effect_empty`). At two ends every pair of labels has the share `1/(n n')` of
  the total on every joint matrix (`two_ends_labels`): the hypothesis of `DetectionRecords.ends_const` holds for
  `n` labels, and the sums over equal and over unequal labels are the two traces with the uniform end
  (`n_labels_ends_const`); at `k = 4`, `n = 10`, the ten labels (`ten_labels`). Together: `n_labels`.

Thing: the labels that the two ends of a return record; two records of one walk.
Unknown: the joint weight of two labels.
Uses: `IsFrame`, `IsFrame.line_sq`, `IsFrame.line_anti`, `lineInst`, `lineInst_val` (`TwoDescriptions`, `SharedRecords`); `EndpointWeights.plusEffect`, `EndpointWeights.uniformEnd`, `EndpointWeights.uniformEnd_kron_apply`, `EndpointWeights.trace_minus_uniform`, `EndpointWeights.correlated`, `EndpointWeights.correlated_marginal`, `EndpointWeights.trace_minus_correlated` (`EndpointWeights.Labels`); `EndpointWeights.retProb`, `EndpointWeights.retModulus`, `EndpointWeights.retModulus_values`, `EndpointWeights.retProb_eq_iff` (`EndpointWeights.Junction`); `EndStates.destWeight`, `EndStates.destWeight_eq_mass`, `EndStates.destWeight_two`, `EndStates.sameOutcome_eq_sum_sq`; `Recurrence.sameOutcome`, `Recurrence.sameOutcome_eq`; `Detection.tendsto_residue`; `DetectionRecords.ends_sums`; `Problem.Graph.Vtx`, `Problem.Graph.Flag`, `Problem.Graph.B`; `Problem.System.over2`, `Problem.System.card_over2`, `Problem.System.card_two_sets`; Mathlib (matrices, Kronecker products, traces, adjoints, finite sums, limits).
Gives: `proj`, `word`, `anticommuting_tests`, `proj_conjTranspose`, `commuting_tests_fail` (1); `frame_tests` (2); `word_weight` (3); `word_trace`, `word_trace_sum` (4); `two_ends_weight`, `two_ends_trace` (5); `ends_const_met`, `eight_labels` (6); `kept_jointly` (7); `one`, `st`, `Br`, `two_records` (8); `layer`, `arrivesAt`, `record`, `one_layer`, `record_dest`, `two_records_dest`, `two_records_two_lines` (9); `matching_pairs`, `matching_modulus`, `uniformEnd_kron_entry`, `matching_every`, `matching_same`, `matching_junction` (10); `arrivalWeight`, `destWeight_eq_sum_arrival`, `arrivalWeight_two`, `card_kept_arrivals`, `matching_kept`, `next_line` (11); `separate_labels` (12); `blocks`, `first_summed` (13); `length_blocks`, `rejected_blocks`, `rejected_trace` (14); `series_real`, `series_complex`, `series_full` (15); `label_effect`, `label_effect_empty` (16); `two_ends_labels` (17); `n_labels_ends_const` (18); `ten_labels` (19); `n_labels` (20).
-/

namespace ClosedDescription.SeparateLabels

open scoped Matrix Kronecker

noncomputable section

/-! ## The outcome projectors of a sign test, and the operator of a list of outcomes -/

/-- The outcome projector of a sign test `A` (of square one): `(1 + A)/2` for the outcome `true`,
`(1 - A)/2` for `false`. -/
noncomputable def proj {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (ε : Bool) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (1 + (if ε then (1 : ℂ) else -1) • A)

/-- The operator of a list of outcomes of two tests taken in alternation, `A` first; the projector of the
last outcome stands on the left. -/
noncomputable def word {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    List Bool → Matrix n n ℂ
  | [] => 1
  | ε :: es => word B A es * proj A ε

/-! ## A. Two tests that anticommute -/

section Tests

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem word_nil (A B : Matrix n n ℂ) : word A B [] = 1 := rfl

theorem word_cons (A B : Matrix n n ℂ) (ε : Bool) (es : List Bool) :
    word A B (ε :: es) = word B A es * proj A ε := rfl

/-- The sign of an outcome squares to one. -/
theorem sign_mul_self (ε : Bool) : (if ε then (1 : ℂ) else -1) * (if ε then (1 : ℂ) else -1) = 1 := by
  cases ε <;> norm_num

theorem star_half_complex : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact Complex.conj_ofReal _

/-- In a ring, `a² = 1` gives `(1 + a)² = 2 (1 + a)`. -/
theorem idem_of_sq {R : Type*} [Ring R] {a : R} (ha : a * a = 1) :
    (1 + a) * (1 + a) = (1 + a) + (1 + a) := by
  have e : (1 + a) * (1 + a) = 1 + a + a + a * a := by noncomm_ring
  rw [e, ha]
  abel

/-- In a ring, `a² = 1` and `ab = -ba` give `(1 + a)(1 + b)(1 + a) = 2 (1 + a)`. -/
theorem sandwich {R : Type*} [Ring R] {a b : R} (ha : a * a = 1) (hab : a * b = -(b * a)) :
    (1 + a) * (1 + b) * (1 + a) = (1 + a) + (1 + a) := by
  have h1 : a * b * a = -b := by rw [hab, neg_mul, mul_assoc, ha, mul_one]
  have e : (1 + a) * (1 + b) * (1 + a) = 1 + a + b + a * b + a + a * a + b * a + a * b * a := by
    noncomm_ring
  rw [e, h1, ha, hab]
  abel

theorem proj_true (A : Matrix n n ℂ) : proj A true = (1 / 2 : ℂ) • (1 + A) := by
  unfold proj
  rw [ite_eq_left rfl, one_smul]

theorem proj_false (A : Matrix n n ℂ) : proj A false = (1 / 2 : ℂ) • (1 - A) := by
  unfold proj
  rw [ite_eq_right Bool.false_ne_true, neg_one_smul, ← sub_eq_add_neg]

theorem proj_mul_self {A : Matrix n n ℂ} (hA : A * A = 1) (ε : Bool) :
    proj A ε * proj A ε = proj A ε := by
  have hx : ((if ε then (1 : ℂ) else -1) • A) * ((if ε then (1 : ℂ) else -1) • A) = 1 := by
    rw [smul_mul_smul_comm, sign_mul_self, one_smul, hA]
  simp only [proj]
  rw [smul_mul_smul_comm, idem_of_sq hx]
  module

theorem proj_true_add_false (A : Matrix n n ℂ) : proj A true + proj A false = 1 := by
  rw [proj_true, proj_false]
  module

/-- **`P Q P = P/2`** for the outcome projectors of two anticommuting tests. -/
theorem proj_mul_proj_mul_proj {A B : Matrix n n ℂ} (hA : A * A = 1) (hAB : A * B = -(B * A))
    (ε ε' : Bool) : proj A ε * proj B ε' * proj A ε = (1 / 2 : ℂ) • proj A ε := by
  have ha : ((if ε then (1 : ℂ) else -1) • A) * ((if ε then (1 : ℂ) else -1) • A) = 1 := by
    rw [smul_mul_smul_comm, sign_mul_self, one_smul, hA]
  have hab : ((if ε then (1 : ℂ) else -1) • A) * ((if ε' then (1 : ℂ) else -1) • B) =
      -(((if ε' then (1 : ℂ) else -1) • B) * ((if ε then (1 : ℂ) else -1) • A)) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hAB,
      mul_comm (if ε then (1 : ℂ) else -1) (if ε' then (1 : ℂ) else -1), smul_neg]
  simp only [proj]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, sandwich ha hab]
  module

/-- **Statement 1.** Two sign tests that anticommute: each outcome projector is idempotent, the two outcomes of
a test add up to one, and `P Q P = P/2`. -/
theorem anticommuting_tests {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1)
    (hAB : A * B = -(B * A)) (ε ε' : Bool) :
    proj A ε * proj A ε = proj A ε ∧ proj A true + proj A false = 1 ∧
      proj A ε * proj B ε' * proj A ε = (1 / 2 : ℂ) • proj A ε :=
  ⟨proj_mul_self hA ε, proj_true_add_false A, proj_mul_proj_mul_proj hA hAB ε ε'⟩

/-- **Statement 1, the adjoint.** For a hermitian test the outcome projectors are hermitian. -/
theorem proj_conjTranspose {A : Matrix n n ℂ} (hA : Aᴴ = A) (ε : Bool) : (proj A ε)ᴴ = proj A ε := by
  cases ε
  · rw [proj_false, Matrix.conjTranspose_smul, star_half_complex, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hA]
  · rw [proj_true, Matrix.conjTranspose_smul, star_half_complex, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hA]

/-- **Statement 1, the hypothesis is needed.** Two tests of square one that commute (here both the identity
of size one) do not give `P Q P = P/2`. -/
theorem commuting_tests_fail :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℂ, A * A = 1 ∧ B * B = 1 ∧ A * B = B * A ∧
      proj A true * proj B true * proj A true ≠ (1 / 2 : ℂ) • proj A true := by
  refine ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, rfl, ?_⟩
  have hP : proj (1 : Matrix (Fin 1) (Fin 1) ℂ) true = 1 := by
    rw [proj_true]
    module
  rw [hP, Matrix.one_mul, Matrix.one_mul]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- **Statement 2.** Two lines of a frame are two anticommuting tests, and the projectors of a line are its
readings on one system. -/
theorem frame_tests {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) (ε ε' : Bool) :
    proj (γ s) ε * proj (γ t) ε' * proj (γ s) ε = (1 / 2 : ℂ) • proj (γ s) ε ∧
      proj (γ s) true = (1 / 2 : ℂ) • (1 + γ s) ∧ proj (γ s) false = (1 / 2 : ℂ) • (1 - γ s) ∧
      (lineInst γ hγ s).1 ε = proj (γ s) ε :=
  ⟨proj_mul_proj_mul_proj (hγ.line_sq s) (hγ.line_anti hst) ε ε', proj_true _, proj_false _,
    lineInst_val hγ s ε⟩

end Tests

/-! ## B. Alternation -/

section Alternation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Statement 3.** Taken in alternation, every outcome after the first halves the weight:
`Wᴴ W = (1/2)^|es| P_A(ε)`. -/
theorem word_weight {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) (ε : Bool) (es : List Bool) :
    (word A B (ε :: es))ᴴ * word A B (ε :: es) = (1 / 2 : ℂ) ^ es.length • proj A ε := by
  induction es generalizing A B ε with
  | nil =>
    rw [word_cons, word_nil, Matrix.one_mul, proj_conjTranspose hAh, proj_mul_self hA, List.length_nil,
      pow_zero, one_smul]
  | cons ε' es ih =>
    have hBA : B * A = -(A * B) := by rw [hAB, neg_neg]
    have h := ih (A := B) (B := A) hB hA hBA hBh hAh ε'
    rw [word_cons, Matrix.conjTranspose_mul, proj_conjTranspose hAh, Matrix.mul_assoc,
      ← Matrix.mul_assoc (word B A (ε' :: es))ᴴ, h, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      proj_mul_proj_mul_proj hA hAB, smul_smul, List.length_cons, pow_succ]

/-- **Statement 4.** The weight of a list, for every matrix `ρ`, depends on its first outcome and its length
only. -/
theorem word_trace {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) (ε : Bool) (es : List Bool) (ρ : Matrix n n ℂ) :
    Matrix.trace (word A B (ε :: es) * ρ * (word A B (ε :: es))ᴴ) =
      (1 / 2 : ℂ) ^ es.length * Matrix.trace (proj A ε * ρ) := by
  rw [Matrix.trace_mul_cycle, word_weight hA hB hAB hAh hBh ε es, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

/-- **Statement 4, the sum.** The weights of the `2 ^ k` lists `ε :: c` add up to the weight of the first
outcome. -/
theorem word_trace_sum {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) (ε : Bool) (k : ℕ) (ρ : Matrix n n ℂ) :
    ∑ c : Fin k → Bool, Matrix.trace (word A B (ε :: List.ofFn c) * ρ * (word A B (ε :: List.ofFn c))ᴴ) =
      Matrix.trace (proj A ε * ρ) := by
  simp only [word_trace hA hB hAB hAh hBh, List.length_ofFn, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  rw [hcard, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [← mul_pow]
  norm_num

end Alternation

/-! ## C. The two ends -/

section TwoEnds

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- **Statement 5.** At two ends the weights of the two lists multiply. -/
theorem two_ends_weight {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') (ε ε' : Bool) (es es' : List Bool) :
    (word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es'))ᴴ * (word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es')) =
      ((1 / 2 : ℂ) ^ es.length * (1 / 2 : ℂ) ^ es'.length) • (proj A ε ⊗ₖ proj A' ε') := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, word_weight hA hB hAB hAh hBh,
    word_weight hA' hB' hAB' hAh' hBh', Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

/-- **Statement 5, on every joint matrix.** For every `R` of the pair, entangled or not. -/
theorem two_ends_trace {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') (ε ε' : Bool) (es es' : List Bool) (R : Matrix (n × n') (n × n') ℂ) :
    Matrix.trace ((word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es')) * R *
        (word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es'))ᴴ) =
      (1 / 2 : ℂ) ^ es.length * (1 / 2 : ℂ) ^ es'.length *
        Matrix.trace ((proj A ε ⊗ₖ proj A' ε') * R) := by
  rw [Matrix.trace_mul_cycle, two_ends_weight hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh', Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- **Statement 6. The hypothesis of `DetectionRecords.ends_const` is met.** The weight `m y z` of the pair
of labels `(y, z)`, the labels being the lists of the later outcomes at the two ends, is kept by the renamings
of each end (indeed it is constant); its total is the weight of the two first outcomes; and with the total `a²`
the sums over equal and over unequal labels are the two traces with the uniform end of `2 ^ k` labels. -/
theorem ends_const_met {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') (k : ℕ) (c : Fin (2 ^ k) ≃ (Fin k → Bool)) (R : Matrix (n × n') (n × n') ℂ)
    (ε ε' : Bool) :
    let m : Fin (2 ^ k) → Fin (2 ^ k) → ℝ := fun y z =>
      (Matrix.trace ((word A B (ε :: List.ofFn (c y)) ⊗ₖ word A' B' (ε' :: List.ofFn (c z))) * R *
        (word A B (ε :: List.ofFn (c y)) ⊗ₖ word A' B' (ε' :: List.ofFn (c z)))ᴴ)).re
    (∀ (σ σ' : Equiv.Perm (Fin (2 ^ k))) y z, m (σ y) (σ' z) = m y z) ∧
      (∀ y z y' z', m y z = m y' z') ∧
      ∑ y, ∑ z, m y z = (Matrix.trace ((proj A ε ⊗ₖ proj A' ε') * R)).re ∧
      ∀ a : ℝ, ∑ y, ∑ z, m y z = a ^ 2 →
        ∑ y, m y y = Matrix.trace (EndpointWeights.plusEffect (2 ^ k) ℝ *
            (EndpointWeights.uniformEnd (2 ^ k) a ⊗ₖ EndpointWeights.uniformEnd (2 ^ k) a)) ∧
          ∑ y, ∑ z, (if y = z then 0 else m y z) = Matrix.trace ((1 - EndpointWeights.plusEffect (2 ^ k) ℝ) *
            (EndpointWeights.uniformEnd (2 ^ k) a ⊗ₖ EndpointWeights.uniformEnd (2 ^ k) a)) := by
  intro m
  have hm : ∀ y z, m y z = (1 / 4 : ℝ) ^ k * (Matrix.trace ((proj A ε ⊗ₖ proj A' ε') * R)).re := by
    intro y z
    simp only [m]
    rw [two_ends_trace hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh']
    simp only [List.length_ofFn]
    have h4 : (1 / 2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k = (((1 / 4 : ℝ) ^ k : ℝ) : ℂ) := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [h4, Complex.re_ofReal_mul]
  have hinv : ∀ (σ σ' : Equiv.Perm (Fin (2 ^ k))) y z, m (σ y) (σ' z) = m y z :=
    fun σ σ' y z => by rw [hm, hm]
  refine ⟨hinv, fun y z y' z' => by rw [hm, hm], ?_, fun a ha => DetectionRecords.ends_sums m hinv a ha⟩
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k = 1 := by
    push_cast
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [← mul_assoc, ← mul_assoc, h2, one_mul]

/-- **Statement 6 at `k = 3`**: the eight labels of three marked lines. -/
theorem eight_labels {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') (c : Fin 8 ≃ (Fin 3 → Bool)) (R : Matrix (n × n') (n × n') ℂ) (ε ε' : Bool) :
    let m : Fin 8 → Fin 8 → ℝ := fun y z =>
      (Matrix.trace ((word A B (ε :: List.ofFn (c y)) ⊗ₖ word A' B' (ε' :: List.ofFn (c z))) * R *
        (word A B (ε :: List.ofFn (c y)) ⊗ₖ word A' B' (ε' :: List.ofFn (c z)))ᴴ)).re
    (∀ (σ σ' : Equiv.Perm (Fin 8)) y z, m (σ y) (σ' z) = m y z) ∧
      ∑ y, ∑ z, m y z = (Matrix.trace ((proj A ε ⊗ₖ proj A' ε') * R)).re ∧
      ∀ a : ℝ, ∑ y, ∑ z, m y z = a ^ 2 →
        ∑ y, m y y = Matrix.trace (EndpointWeights.plusEffect 8 ℝ *
            (EndpointWeights.uniformEnd 8 a ⊗ₖ EndpointWeights.uniformEnd 8 a)) ∧
          ∑ y, ∑ z, (if y = z then 0 else m y z) = Matrix.trace ((1 - EndpointWeights.plusEffect 8 ℝ) *
            (EndpointWeights.uniformEnd 8 a ⊗ₖ EndpointWeights.uniformEnd 8 a)) := by
  have h := ends_const_met hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' 3 c R ε ε'
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end TwoEnds

/-! ## C. A label kept jointly -/

/-- **Statement 7.** The product of two uniform ends and the correlated state have the same marginal `1/n` at
each end; the weights of unequal labels are `1 - 1/n` and `0`, which differ. -/
theorem kept_jointly {n : ℕ} (hn : 2 ≤ n) :
    (∀ i j : Fin n, ∑ q : Fin n, (EndpointWeights.uniformEnd n 1 ⊗ₖ EndpointWeights.uniformEnd n 1) (i, q) (j, q) =
        if i = j then 1 / (n : ℝ) else 0) ∧
    (∀ i j : Fin n, ∑ q : Fin n, (EndpointWeights.uniformEnd n 1 ⊗ₖ EndpointWeights.uniformEnd n 1) (q, i) (q, j) =
        if i = j then 1 / (n : ℝ) else 0) ∧
    (∀ i j : Fin n, ∑ q : Fin n, EndpointWeights.correlated n (i, q) (j, q) = if i = j then 1 / (n : ℝ) else 0) ∧
    (∀ i j : Fin n, ∑ q : Fin n, EndpointWeights.correlated n (q, i) (q, j) = if i = j then 1 / (n : ℝ) else 0) ∧
    Matrix.trace ((1 - EndpointWeights.plusEffect n ℝ) *
        (EndpointWeights.uniformEnd n 1 ⊗ₖ EndpointWeights.uniformEnd n 1)) = 1 - 1 / (n : ℝ) ∧
    Matrix.trace ((1 - EndpointWeights.plusEffect n ℝ) * EndpointWeights.correlated n) = 0 ∧
    (1 - 1 / (n : ℝ)) ≠ 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsq : (n : ℝ) * (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [sq, ← mul_assoc, mul_one_div_cancel hn0, one_mul]
  refine ⟨fun i j => ?_, fun i j => ?_, EndpointWeights.correlated_marginal, fun i j => ?_, ?_,
    EndpointWeights.trace_minus_correlated, ?_⟩
  · simp only [EndpointWeights.uniformEnd_kron_apply, Prod.mk.injEq, and_true]
    by_cases hij : i = j
    · simp only [ite_eq_left hij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hsq
    · simp only [ite_eq_right hij, Finset.sum_const_zero]
  · simp only [EndpointWeights.uniformEnd_kron_apply, Prod.mk.injEq, true_and]
    by_cases hij : i = j
    · simp only [ite_eq_left hij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hsq
    · simp only [ite_eq_right hij, Finset.sum_const_zero]
  · simp only [EndpointWeights.correlated, EndpointWeights.plusEffect, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hq
        simp [hq]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun q _ => ?_
      have : ((q, i) : Fin n × Fin n) ≠ (q, j) := fun h => hij (congrArg Prod.snd h)
      simp [this]
  · rw [EndpointWeights.trace_minus_uniform (by omega), one_pow, one_mul]
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    intro h
    linarith

/-! ## D. Two records of one walk -/

section Walk

open Problem.Graph

/-- The vector of ones on the eighty arrivals. -/
def one : Flag → ℝ := fun _ => 1

/-- The stationary weight of the walk: `1/80` on every arrival. -/
def st : Flag → ℝ := fun _ => 1 / 80

/-- The walk on the eighty arrivals, over the reals. -/
def Br : Matrix Flag Flag ℝ := B.map (Nat.cast : ℕ → ℝ)

theorem one_at (x : Flag) : one x = 1 := rfl

theorem st_at (x : Flag) : st x = 1 / 80 := rfl

theorem mulVec_flag (M : Matrix Flag Flag ℝ) (v : Flag → ℝ) (x : Flag) : (M *ᵥ v) x = ∑ y, M x y * v y := rfl

theorem one_dotProduct (v : Flag → ℝ) : one ⬝ᵥ v = ∑ x, v x := by
  simp only [dotProduct, one_at, one_mul]

theorem one_dot_mulVec_st (M : Matrix Flag Flag ℝ) : one ⬝ᵥ M.mulVec st = ∑ x, ∑ z, M x z * (1 / 80) := by
  rw [one_dotProduct]
  simp only [mulVec_flag, st_at]

/-- **Statement 8. Two records of one stationary walk factorize at its pole.** -/
theorem two_records (K K' : Matrix Flag Flag ℝ) :
    Filter.Tendsto
      (fun u : ℝ => (1 - 4 * u) * (one ⬝ᵥ (K' * ((1 : Matrix Flag Flag ℝ) - u • Br)⁻¹ * K).mulVec st))
      (nhdsWithin (1 / 4) {1 / 4}ᶜ) (nhds ((one ⬝ᵥ K'.mulVec st) * (one ⬝ᵥ K.mulVec st))) := by
  have hJ : ∀ w : Flag → ℝ, (Matrix.of fun _ _ : Flag => (1 : ℝ)) *ᵥ w = (one ⬝ᵥ w) • one := by
    intro w
    funext x
    rw [mulVec_flag, one_dotProduct]
    simp only [Matrix.of_apply, one_mul, Pi.smul_apply, smul_eq_mul, one_at, mul_one]
  have hst : st = (1 / 80 : ℝ) • one := by
    funext x
    simp only [st_at, Pi.smul_apply, smul_eq_mul, one_at, mul_one]
  have hlin : ∀ (c : ℝ) (M : Matrix Flag Flag ℝ),
      one ⬝ᵥ (K' * (c • M) * K) *ᵥ st = c * (one ⬝ᵥ (K' * M * K) *ᵥ st) := by
    intro c M
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hc : Continuous fun M : Matrix Flag Flag ℝ => one ⬝ᵥ (K' * M * K) *ᵥ st :=
    continuous_const.dotProduct
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mulVec
        continuous_const)
  have hres : Filter.Tendsto (fun u : ℝ => (1 - 4 * u) • ((1 : Matrix Flag Flag ℝ) - u • Br)⁻¹)
      (nhdsWithin (1 / 4) {1 / 4}ᶜ) (nhds ((1 / 80 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ))) := by
    have h := Detection.tendsto_residue.const_smul (-4 : ℝ)
    rw [smul_smul, show (-4 : ℝ) * -(1 / 320) = 1 / 80 by norm_num] at h
    refine h.congr fun u => ?_
    rw [show Br = B.map (Nat.cast : ℕ → ℝ) from rfl, smul_smul]
    congr 1
    ring
  have hval : one ⬝ᵥ (K' * ((1 / 80 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ)) * K) *ᵥ st =
      (one ⬝ᵥ K'.mulVec st) * (one ⬝ᵥ K.mulVec st) := by
    rw [hlin, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul]
    have hK' : K' *ᵥ st = (1 / 80 : ℝ) • (K' *ᵥ one) := by rw [hst, Matrix.mulVec_smul]
    rw [hK', dotProduct_smul, smul_eq_mul]
    ring
  rw [← hval]
  exact ((hc.tendsto _).comp hres).congr fun u => hlin _ _

/-- The layer of the ten two-line outcomes: the arrivals over them. -/
def layer : Matrix Flag Flag ℝ := Matrix.diagonal fun x => if x.1.1.card = 2 then 1 else 0

/-- The arrivals at the outcome `y`. -/
def arrivesAt (y : Vtx) : Matrix Flag Flag ℝ := Matrix.diagonal fun x => if x.1 = y then 1 else 0

/-- The record of one destination: from the layer, one step of the walk, at `y`. -/
def record (y : Vtx) : Matrix Flag Flag ℝ := arrivesAt y * ((1 / 4 : ℝ) • Br) * layer

theorem record_apply (y : Vtx) (x z : Flag) :
    record y x z =
      (if x.1 = y then 1 else 0) * ((1 / 4 : ℝ) * (B x z : ℝ)) * (if z.1.1.card = 2 then 1 else 0) := by
  simp only [record, arrivesAt, layer, Br, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]

theorem card_layer : (Finset.univ.filter fun x : Flag => x.1.1.card = 2).card = 50 :=
  Problem.System.card_over2

/-- **Statement 9, the layer.** The stationary walk is in the layer of the two-line outcomes with `5/8`. -/
theorem one_layer : one ⬝ᵥ layer.mulVec st = 5 / 8 := by
  rw [one_dotProduct]
  simp only [layer, Matrix.mulVec_diagonal, st_at]
  rw [← Finset.sum_mul, Finset.sum_boole, card_layer]
  norm_num

/-- **Statement 9, the record of one destination**: divided by the weight of the layer it is the law of
destinations. -/
theorem record_dest (y : Vtx) :
    (one ⬝ᵥ (record y).mulVec st) / (5 / 8) = (EndStates.destWeight y : ℝ) := by
  have hL : one ⬝ᵥ (record y).mulVec st =
      ∑ s : Fin 5, ∑ z : Flag,
        (1 / 4 : ℝ) * (B (y, s) z : ℝ) * (if z.1.1.card = 2 then 1 else 0) * (1 / 80) := by
    rw [one_dot_mulVec_st, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => ?_
      rw [record_apply, ite_eq_left rfl]
      ring
    · intro S _ hS
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun z _ => ?_
      rw [record_apply]
      simp [hS]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hL, EndStates.destWeight_eq_mass]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div, Problem.System.over2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- **Statement 9, two records**: at the pole the records of two destinations give the product of the two
laws. -/
theorem two_records_dest (y z : Vtx) :
    Filter.Tendsto
      (fun u : ℝ => (1 - 4 * u) / (5 / 8) ^ 2 *
        (one ⬝ᵥ (record z * ((1 : Matrix Flag Flag ℝ) - u • Br)⁻¹ * record y).mulVec st))
      (nhdsWithin (1 / 4) {1 / 4}ᶜ)
      (nhds ((EndStates.destWeight z : ℝ) * (EndStates.destWeight y : ℝ))) := by
  have h := (two_records (record y) (record z)).div_const ((5 / 8 : ℝ) ^ 2)
  have e : (one ⬝ᵥ (record z).mulVec st) * (one ⬝ᵥ (record y).mulVec st) / (5 / 8) ^ 2 =
      (EndStates.destWeight z : ℝ) * (EndStates.destWeight y : ℝ) := by
    rw [← record_dest z, ← record_dest y]
    ring
  rw [e] at h
  refine h.congr fun u => ?_
  ring

/-- **Statement 9 at two lines**: the limit is `(3/50)²`. -/
theorem two_records_two_lines {y z : Vtx} (hy : y.1.card = 2) (hz : z.1.card = 2) :
    Filter.Tendsto
      (fun u : ℝ => (1 - 4 * u) / (5 / 8) ^ 2 *
        (one ⬝ᵥ (record z * ((1 : Matrix Flag Flag ℝ) - u • Br)⁻¹ * record y).mulVec st))
      (nhdsWithin (1 / 4) {1 / 4}ᶜ) (nhds ((3 / 50 : ℝ) ^ 2)) := by
  have h := two_records_dest y z
  rw [EndStates.destWeight_two z hz, EndStates.destWeight_two y hy] at h
  have e : ((3 / 50 : ℚ) : ℝ) * ((3 / 50 : ℚ) : ℝ) = (3 / 50 : ℝ) ^ 2 := by
    push_cast
    ring
  rw [e] at h
  exact h

/-! ## E. The matching, pair by pair -/

/-- There is a two-line outcome, and the line `2` is not one of its lines. -/
theorem exists_two_line : ∃ y : Vtx, y.1.card = 2 ∧ (2 : Fin 5) ∉ y.1 :=
  ⟨⟨{0, 1}, by decide⟩, by decide, by decide⟩

theorem destWeight_two_real {y : Vtx} (hy : y.1.card = 2) : (EndStates.destWeight y : ℝ) = 3 / 50 := by
  rw [EndStates.destWeight_two y hy]
  norm_num

/-- **Statement 10.** The two ends and the path weigh every ordered pair of two-line outcomes alike exactly
when `a² = 9/25`. -/
theorem matching_pairs (a : ℝ) :
    (∀ y z : Vtx, y.1.card = 2 → z.1.card = 2 →
        a ^ 2 / 10 ^ 2 = (EndStates.destWeight y : ℝ) * (EndStates.destWeight z : ℝ)) ↔ a ^ 2 = 9 / 25 := by
  constructor
  · intro h
    obtain ⟨y0, hy0, -⟩ := exists_two_line
    have h0 := h y0 y0 hy0 hy0
    rw [destWeight_two_real hy0] at h0
    linarith
  · intro ha y z hy hz
    rw [destWeight_two_real hy, destWeight_two_real hz, ha]
    norm_num

/-- **Statement 10, the modulus.** For `0 ≤ a` the condition is `a = 3/5`, the return modulus of five lines. -/
theorem matching_modulus {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 = 9 / 25 ↔ a = EndpointWeights.retModulus 5 Real.pi := by
  rw [EndpointWeights.retModulus_values.2.1]
  constructor
  · intro h
    have h2 : (a - 3 / 5) * (a + 3 / 5) = 0 := by
      have : (a - 3 / 5) * (a + 3 / 5) = a ^ 2 - 9 / 25 := by ring
      rw [this, h]
      ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  · intro h
    rw [h]
    norm_num

/-- **Statement 10, the entry of the product of the two uniform ends.** -/
theorem uniformEnd_kron_entry (a : ℝ) (i j : Fin 10) :
    (EndpointWeights.uniformEnd 10 a ⊗ₖ EndpointWeights.uniformEnd 10 a) (i, j) (i, j) = a ^ 2 / 10 ^ 2 := by
  rw [EndpointWeights.uniformEnd_kron_apply, ite_eq_left rfl, div_pow]
  norm_num

/-- **Statement 10, on every function of the two labels.** -/
theorem matching_every (a : ℝ) :
    (∀ f : Vtx → Vtx → ℝ,
        ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
            ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), a ^ 2 / 10 ^ 2 * f y z =
          ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
            ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
              (EndStates.destWeight y : ℝ) * (EndStates.destWeight z : ℝ) * f y z) ↔
      a ^ 2 = 9 / 25 := by
  have hd : ∀ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), (EndStates.destWeight y : ℝ) = 3 / 50 :=
    fun y hy => destWeight_two_real (Finset.mem_filter.1 hy).2
  have hsum : ∀ f : Vtx → Vtx → ℝ,
      ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
          ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
            (EndStates.destWeight y : ℝ) * (EndStates.destWeight z : ℝ) * f y z =
        9 / 2500 * ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
          ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), f y z := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hd y hy, hd z hz]
    ring
  have hsum' : ∀ f : Vtx → Vtx → ℝ,
      ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
          ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), a ^ 2 / 10 ^ 2 * f y z =
        a ^ 2 / 10 ^ 2 * ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
          ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), f y z := by
    intro f
    simp only [Finset.mul_sum]
  have hone : ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
      ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), (1 : ℝ) = 100 := by
    simp only [Finset.sum_const, Problem.System.card_two_sets, nsmul_eq_mul]
    norm_num
  constructor
  · intro h
    have h1 := h (fun _ _ => 1)
    rw [hsum', hsum, hone] at h1
    linarith
  · intro ha f
    rw [hsum', hsum, ha]
    ring

/-- **Statement 10, on equal labels**: the equality reads `a²/10 = sameOutcome`, and this one equality is again
`a² = 9/25`. -/
theorem matching_same (a : ℝ) :
    (∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
          ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
            a ^ 2 / 10 ^ 2 * (if y = z then (1 : ℝ) else 0) =
        ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
          ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
            (EndStates.destWeight y : ℝ) * (EndStates.destWeight z : ℝ) * (if y = z then (1 : ℝ) else 0) ↔
      a ^ 2 / 10 = (Recurrence.sameOutcome : ℝ)) ∧
    (a ^ 2 / 10 = (Recurrence.sameOutcome : ℝ) ↔ a ^ 2 = 9 / 25) := by
  have hl : ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
      ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
        a ^ 2 / 10 ^ 2 * (if y = z then (1 : ℝ) else 0) = a ^ 2 / 10 := by
    have h : ∀ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
        ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
          a ^ 2 / 10 ^ 2 * (if y = z then (1 : ℝ) else 0) = a ^ 2 / 10 ^ 2 := by
      intro y hy
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left hy]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Problem.System.card_two_sets, nsmul_eq_mul]
    push_cast
    ring
  have hr : ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
      ∑ z ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2),
        (EndStates.destWeight y : ℝ) * (EndStates.destWeight z : ℝ) * (if y = z then (1 : ℝ) else 0) =
      (Recurrence.sameOutcome : ℝ) := by
    rw [EndStates.sameOutcome_eq_sum_sq]
    push_cast
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hy, sq]
  have hs : (Recurrence.sameOutcome : ℝ) = 9 / 250 := by
    rw [Recurrence.sameOutcome_eq]
    norm_num
  refine ⟨by rw [hl, hr], ?_⟩
  rw [hs]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    norm_num

/-- **Statement 10, the junction.** With `a² = retProb 5 δ` the equality on equal labels is the hypothesis on
five lines of `EndpointWeights.junction_phases`, and it fixes the phase `δ = π mod 2π`. -/
theorem matching_junction (a δ : ℝ) (ha : a ^ 2 = EndpointWeights.retProb 5 δ) :
    (a ^ 2 / 10 = (Recurrence.sameOutcome : ℝ) ↔ EndpointWeights.retProb 5 δ / 10 = 9 / 250) ∧
      (a ^ 2 / 10 = (Recurrence.sameOutcome : ℝ) →
        EndpointWeights.retProb 5 δ = 9 / 25 ∧ ∃ k : ℤ, δ = Real.pi + 2 * Real.pi * k) := by
  have hs : (Recurrence.sameOutcome : ℝ) = 9 / 250 := by
    rw [Recurrence.sameOutcome_eq]
    norm_num
  constructor
  · rw [hs, ha]
  · intro h
    rw [hs, ha] at h
    have e : EndpointWeights.retProb 5 δ = 9 / 25 := by linarith
    refine ⟨e, (EndpointWeights.retProb_eq_iff 5 (by norm_num) δ).1 ?_⟩
    rw [e]
    norm_num

/-- The weight of the arrival at `y` along the line `t`: the summand of `EndStates.destWeight`. -/
def arrivalWeight (y : Vtx) (t : Fin 5) : ℚ :=
  ∑ x ∈ Problem.System.over2,
    (1 / (Problem.System.over2.card : ℚ)) * ((B (y, t) x : ℚ) / ((Finset.univ.erase x.2).card : ℚ))

/-- **Statement 11.** The law of destinations is the sum over the incoming line. -/
theorem destWeight_eq_sum_arrival (y : Vtx) : EndStates.destWeight y = ∑ t, arrivalWeight y t := rfl

theorem card_erase_five (t : Fin 5) : (Finset.univ.erase t).card = 4 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]

theorem arrivalWeight_eq_count (y : Vtx) (t : Fin 5) :
    arrivalWeight y t = ((∑ x ∈ Problem.System.over2, B (y, t) x : ℕ) : ℚ) / 200 := by
  unfold arrivalWeight
  rw [Problem.System.card_over2]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [card_erase_five x.2]
  push_cast
  ring

/-- From the fifty arrivals over two-line outcomes, `B` reaches the arrival `(y, t)` four times when `t` is not
a line of `y`, and never when it is. -/
theorem count_arrivals : ∀ y : Vtx, y.1.card = 2 → ∀ t : Fin 5,
    ∑ x ∈ Problem.System.over2, B (y, t) x = if t ∈ y.1 then 0 else 4 := by
  decide +kernel

/-- **Statement 11, at two lines**: `0` on a line of the outcome and `1/50` off it. -/
theorem arrivalWeight_two (y : Vtx) (hy : y.1.card = 2) (t : Fin 5) :
    arrivalWeight y t = if t ∈ y.1 then 0 else 1 / 50 := by
  rw [arrivalWeight_eq_count, count_arrivals y hy t]
  split_ifs <;> norm_num

/-- **Statement 11, the number of the arrivals kept**: thirty. -/
theorem card_kept_arrivals :
    (Finset.univ.filter fun p : Vtx × Fin 5 => p.1.1.card = 2 ∧ p.2 ∉ p.1.1).card = 30 := by
  decide +kernel

/-- **Statement 11, the matching with the incoming line kept.** -/
theorem matching_kept (a : ℝ) :
    (∀ (y : Vtx) (t : Fin 5) (z : Vtx) (t' : Fin 5), y.1.card = 2 → t ∉ y.1 → z.1.card = 2 → t' ∉ z.1 →
        a ^ 2 / 30 ^ 2 = (arrivalWeight y t : ℝ) * (arrivalWeight z t' : ℝ)) ↔ a ^ 2 = 9 / 25 := by
  constructor
  · intro h
    obtain ⟨y0, hy0, h2⟩ := exists_two_line
    have h0 := h y0 2 y0 2 hy0 h2 hy0 h2
    rw [arrivalWeight_two y0 hy0, ite_eq_right h2] at h0
    push_cast at h0
    linarith
  · intro ha y t z t' hy ht hz ht'
    rw [arrivalWeight_two y hy, ite_eq_right ht, arrivalWeight_two z hz, ite_eq_right ht', ha]
    push_cast
    norm_num

theorem card_next : ∀ y : Vtx, y.1.card = 2 → ∀ j : Fin 5,
    (Finset.univ.filter (fun t => t ∉ y.1 ∧ t ≠ j)).card = if j ∈ y.1 then 3 else 2 := by
  decide +kernel

/-- **Statement 11, the next line after an arrival**: `1/4` for a line of the outcome, `1/6` for another. -/
theorem next_line (y : Vtx) (hy : y.1.card = 2) (j : Fin 5) :
    (∑ t ∈ Finset.univ.filter (fun t => t ∉ y.1 ∧ t ≠ j), arrivalWeight y t * (1 / 4)) /
        EndStates.destWeight y = if j ∈ y.1 then 1 / 4 else 1 / 6 := by
  have h : ∀ t ∈ Finset.univ.filter (fun t => t ∉ y.1 ∧ t ≠ j),
      arrivalWeight y t * (1 / 4) = 1 / 50 * (1 / 4) := by
    intro t ht
    rw [arrivalWeight_two y hy t, ite_eq_right (Finset.mem_filter.1 ht).2.1]
  rw [EndStates.destWeight_two y hy, Finset.sum_congr rfl h, Finset.sum_const, card_next y hy j,
    nsmul_eq_mul]
  split_ifs <;> norm_num

end Walk

/-! ## F. One statement -/

open Problem.Graph in
/-- **Statement 12.** Alternation (3), the two ends (5), the constancy of the weight of a pair of labels (6),
two records of one walk (8) and the matching pair by pair (10), in one theorem. -/
theorem separate_labels {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') :
    (∀ (ε : Bool) (es : List Bool),
      (word A B (ε :: es))ᴴ * word A B (ε :: es) = (1 / 2 : ℂ) ^ es.length • proj A ε) ∧
    (∀ (ε ε' : Bool) (es es' : List Bool),
      (word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es'))ᴴ * (word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es')) =
          ((1 / 2 : ℂ) ^ es.length * (1 / 2 : ℂ) ^ es'.length) • (proj A ε ⊗ₖ proj A' ε') ∧
        ∀ R : Matrix (n × n') (n × n') ℂ,
          Matrix.trace ((word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es')) * R *
              (word A B (ε :: es) ⊗ₖ word A' B' (ε' :: es'))ᴴ) =
            (1 / 2 : ℂ) ^ es.length * (1 / 2 : ℂ) ^ es'.length *
              Matrix.trace ((proj A ε ⊗ₖ proj A' ε') * R)) ∧
    (∀ (k : ℕ) (c : Fin (2 ^ k) ≃ (Fin k → Bool)) (R : Matrix (n × n') (n × n') ℂ) (ε ε' : Bool),
      let m : Fin (2 ^ k) → Fin (2 ^ k) → ℝ := fun y z =>
        (Matrix.trace ((word A B (ε :: List.ofFn (c y)) ⊗ₖ word A' B' (ε' :: List.ofFn (c z))) * R *
          (word A B (ε :: List.ofFn (c y)) ⊗ₖ word A' B' (ε' :: List.ofFn (c z)))ᴴ)).re
      ∀ (σ σ' : Equiv.Perm (Fin (2 ^ k))) y z, m (σ y) (σ' z) = m y z) ∧
    (∀ K K' : Matrix Flag Flag ℝ,
      Filter.Tendsto
        (fun u : ℝ => (1 - 4 * u) * (one ⬝ᵥ (K' * ((1 : Matrix Flag Flag ℝ) - u • Br)⁻¹ * K).mulVec st))
        (nhdsWithin (1 / 4) {1 / 4}ᶜ) (nhds ((one ⬝ᵥ K'.mulVec st) * (one ⬝ᵥ K.mulVec st)))) ∧
    (∀ a : ℝ, (∀ y z : Vtx, y.1.card = 2 → z.1.card = 2 →
        a ^ 2 / 10 ^ 2 = (EndStates.destWeight y : ℝ) * (EndStates.destWeight z : ℝ)) ↔ a ^ 2 = 9 / 25) :=
  ⟨word_weight hA hB hAB hAh hBh,
    fun ε ε' es es' => ⟨two_ends_weight hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' ε ε' es es',
      two_ends_trace hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' ε ε' es es'⟩,
    fun k c R ε ε' => (ends_const_met hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' k c R ε ε').1,
    two_records, matching_pairs⟩

/-! ## G. A label among `n`, by repeating until one of `n` specified strings occurs -/

section Labels

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The outcomes after the first: `r` rejected blocks of `k` outcomes, then the accepted block `c`. -/
def blocks {k r : ℕ} {S : Finset (Fin k → Bool)} (bs : Fin r → {b : Fin k → Bool // b ∉ S})
    (c : Fin k → Bool) : List Bool :=
  (List.ofFn fun i => List.ofFn (bs i).1).flatten ++ List.ofFn c

/-- **Statement 13. The first outcome summed**: the two lists `true :: es` and `false :: es` together weigh
`(1/2)^|es|` times the identity, whatever the state. -/
theorem first_summed {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) (es : List Bool) :
    ∑ ε : Bool, (word A B (ε :: es))ᴴ * word A B (ε :: es) = (1 / 2 : ℂ) ^ es.length • (1 : Matrix n n ℂ) := by
  rw [Fintype.sum_bool, word_weight hA hB hAB hAh hBh, word_weight hA hB hAB hAh hBh, ← smul_add,
    proj_true_add_false]

/-- **Statement 14, the length**: after `r` rejected blocks and the accepted one, `k (r + 1)` outcomes follow
the first. -/
theorem length_blocks {k r : ℕ} {S : Finset (Fin k → Bool)} (bs : Fin r → {b : Fin k → Bool // b ∉ S})
    (c : Fin k → Bool) : (blocks bs c).length = k * (r + 1) := by
  simp only [blocks, List.length_append, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.length_ofFn, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- The strings of `k` outcomes that are not specified: `2 ^ k - |S|` of them. -/
theorem card_rejected {k : ℕ} (S : Finset (Fin k → Bool)) :
    Fintype.card {b : Fin k → Bool // b ∉ S} = 2 ^ k - S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  simp

/-- The sequences of `r` rejected blocks: `(2 ^ k - |S|) ^ r` of them. -/
theorem card_rejected_seqs {k : ℕ} (S : Finset (Fin k → Bool)) (r : ℕ) :
    Fintype.card (Fin r → {b : Fin k → Bool // b ∉ S}) = (2 ^ k - S.card) ^ r := by
  rw [Fintype.card_fun, Fintype.card_fin, card_rejected]

/-- **Statement 14. After `r` rejected blocks** the accepted block `c`, with the first outcome summed, weighs
`(2^k - |S|)^r (1/2)^{k(r+1)}` times the identity, for every `S`, `r` and `c`. -/
theorem rejected_blocks {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) {k : ℕ} (S : Finset (Fin k → Bool)) (r : ℕ) (c : Fin k → Bool) :
    ∑ bs : Fin r → {b : Fin k → Bool // b ∉ S}, ∑ ε : Bool,
        (word A B (ε :: blocks bs c))ᴴ * word A B (ε :: blocks bs c) =
      (((2 ^ k - S.card : ℕ) : ℂ) ^ r * (1 / 2 : ℂ) ^ (k * (r + 1))) • (1 : Matrix n n ℂ) := by
  simp only [first_summed hA hB hAB hAh hBh, length_blocks]
  rw [← Finset.sum_smul, Finset.sum_const, Finset.card_univ, card_rejected_seqs, nsmul_eq_mul, Nat.cast_pow]

/-- `∑ᵢ ∑ⱼ tr(Xᵢⱼ ρ) = tr((∑ᵢ ∑ⱼ Xᵢⱼ) ρ)`. -/
theorem sum_sum_trace_mul {m : Type*} [Fintype m] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → κ → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    ∑ i, ∑ j, Matrix.trace (X i j * ρ) = Matrix.trace ((∑ i, ∑ j, X i j) * ρ) := by
  simp only [Finset.sum_mul, Matrix.trace_sum]

/-- **Statement 14, on a matrix `ρ`**: the weight of the accepted block after `r` rejected ones is
`(2^k - |S|)^r (1/2)^{k(r+1)} tr ρ`. -/
theorem rejected_trace {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) {k : ℕ} (S : Finset (Fin k → Bool)) (r : ℕ) (c : Fin k → Bool)
    (ρ : Matrix n n ℂ) :
    ∑ bs : Fin r → {b : Fin k → Bool // b ∉ S}, ∑ ε : Bool,
        Matrix.trace (word A B (ε :: blocks bs c) * ρ * (word A B (ε :: blocks bs c))ᴴ) =
      ((2 ^ k - S.card : ℕ) : ℂ) ^ r * (1 / 2 : ℂ) ^ (k * (r + 1)) * Matrix.trace ρ := by
  have h : ∀ (bs : Fin r → {b : Fin k → Bool // b ∉ S}) (ε : Bool),
      Matrix.trace (word A B (ε :: blocks bs c) * ρ * (word A B (ε :: blocks bs c))ᴴ) =
        Matrix.trace ((word A B (ε :: blocks bs c))ᴴ * word A B (ε :: blocks bs c) * ρ) :=
    fun bs ε => Matrix.trace_mul_cycle _ _ _
  simp only [h]
  rw [sum_sum_trace_mul, rejected_blocks hA hB hAB hAh hBh S r c, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- At most `2 ^ k` strings of `k` outcomes are specified. -/
theorem card_le_two_pow {k : ℕ} (S : Finset (Fin k → Bool)) : S.card ≤ 2 ^ k :=
  calc S.card ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ S
    _ = 2 ^ k := by simp

/-- The weight of `r` rejections is not negative. -/
theorem series_term_nonneg (N k r : ℕ) : 0 ≤ ((2 ^ k - N : ℕ) : ℝ) ^ r * (1 / 2 : ℝ) ^ (k * (r + 1)) := by
  positivity

/-- **Statement 15. The series**: for `1 ≤ N ≤ 2 ^ k` the weights `(2^k - N)^r (1/2)^{k(r+1)}` of `r`
rejections add up to `1/N` (a geometric series of ratio `(2^k - N)/2^k`). -/
theorem series_real {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ 2 ^ k) :
    HasSum (fun r : ℕ => ((2 ^ k - N : ℕ) : ℝ) ^ r * (1 / 2 : ℝ) ^ (k * (r + 1))) (1 / (N : ℝ)) := by
  have hcast : ((2 ^ k - N : ℕ) : ℝ) = (2 : ℝ) ^ k - N := by
    rw [Nat.cast_sub hNk, Nat.cast_pow, Nat.cast_ofNat]
  have h2k : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN0
  have hq : ((2 ^ k - N : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k = 1 - (N : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [hcast, sub_mul, h2k]
  have hpos : 0 < (N : ℝ) * (1 / 2 : ℝ) ^ k := mul_pos hN0 (by positivity)
  have hq0 : 0 ≤ ((2 ^ k - N : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  have hq1 : ((2 ^ k - N : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k < 1 := by
    rw [hq]
    linarith
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_right ((1 / 2 : ℝ) ^ k)
  convert h using 1
  · funext r
    ring
  · rw [hq, sub_sub_cancel]
    field_simp

/-- **Statement 15, over `ℂ`.** -/
theorem series_complex {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ 2 ^ k) :
    HasSum (fun r : ℕ => ((2 ^ k - N : ℕ) : ℂ) ^ r * (1 / 2 : ℂ) ^ (k * (r + 1))) (1 / (N : ℂ)) := by
  have h := Complex.hasSum_ofReal.2 (series_real hN hNk)
  convert h using 1
  · funext r
    push_cast
    ring
  · push_cast
    ring

/-- **Statement 15, nothing rejected**: at `N = 2 ^ k` only `r = 0` contributes. -/
theorem series_full (k r : ℕ) (hr : 1 ≤ r) :
    ((2 ^ k - 2 ^ k : ℕ) : ℝ) ^ r * (1 / 2 : ℝ) ^ (k * (r + 1)) = 0 := by
  rw [Nat.sub_self, Nat.cast_zero, zero_pow (by omega), zero_mul]

/-- **Statement 16. The effect of a label**: summed over the number of rejected blocks, the accepted block `c`
has the effect `(1/|S|)` times the identity, whatever the state, and on every matrix `ρ` the weight
`tr ρ / |S|`. -/
theorem label_effect {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A))
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) {k : ℕ} (S : Finset (Fin k → Bool)) (hS : 1 ≤ S.card)
    (c : Fin k → Bool) :
    HasSum (fun r : ℕ => ∑ bs : Fin r → {b : Fin k → Bool // b ∉ S}, ∑ ε : Bool,
        (word A B (ε :: blocks bs c))ᴴ * word A B (ε :: blocks bs c))
      ((1 / (S.card : ℂ)) • (1 : Matrix n n ℂ)) ∧
    ∀ ρ : Matrix n n ℂ, HasSum (fun r : ℕ => ∑ bs : Fin r → {b : Fin k → Bool // b ∉ S}, ∑ ε : Bool,
        Matrix.trace (word A B (ε :: blocks bs c) * ρ * (word A B (ε :: blocks bs c))ᴴ))
      (Matrix.trace ρ / (S.card : ℂ)) := by
  have hs := series_complex hS (card_le_two_pow S)
  refine ⟨?_, fun ρ => ?_⟩
  · have h := hs.smul_const (1 : Matrix n n ℂ)
    convert h using 1
    funext r
    exact rejected_blocks hA hB hAB hAh hBh S r c
  · have h := hs.mul_right (Matrix.trace ρ)
    convert h using 1
    · funext r
      exact rejected_trace hA hB hAB hAh hBh S r c ρ
    · ring

/-- **Statement 16, no specified string.** With `S = ∅` every block is rejected: the term of every `r` is
`(2^k)^r (1/2)^{k(r+1)} = (1/2)^k` times the identity, and the series of the effects does not converge unless
the identity is zero (matrices of size zero). -/
theorem label_effect_empty {A B : Matrix n n ℂ} (hA : A * A = 1) (hB : B * B = 1)
    (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B) {k : ℕ} (c : Fin k → Bool) :
    (∀ r : ℕ, ∑ bs : Fin r → {b : Fin k → Bool // b ∉ (∅ : Finset (Fin k → Bool))}, ∑ ε : Bool,
        (word A B (ε :: blocks bs c))ᴴ * word A B (ε :: blocks bs c) =
      (1 / 2 : ℂ) ^ k • (1 : Matrix n n ℂ)) ∧
    ((1 : Matrix n n ℂ) ≠ 0 →
      ¬ Summable fun r : ℕ => ∑ bs : Fin r → {b : Fin k → Bool // b ∉ (∅ : Finset (Fin k → Bool))},
        ∑ ε : Bool, (word A B (ε :: blocks bs c))ᴴ * word A B (ε :: blocks bs c)) := by
  have h2 : (2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hterm : ∀ r : ℕ, ∑ bs : Fin r → {b : Fin k → Bool // b ∉ (∅ : Finset (Fin k → Bool))},
      ∑ ε : Bool, (word A B (ε :: blocks bs c))ᴴ * word A B (ε :: blocks bs c) =
        (1 / 2 : ℂ) ^ k • (1 : Matrix n n ℂ) := by
    intro r
    rw [rejected_blocks hA hB hAB hAh hBh ∅ r c, Finset.card_empty, Nat.sub_zero]
    congr 1
    calc ((2 ^ k : ℕ) : ℂ) ^ r * (1 / 2 : ℂ) ^ (k * (r + 1))
        = ((2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k) ^ r * (1 / 2 : ℂ) ^ k := by
          push_cast
          ring
      _ = (1 / 2 : ℂ) ^ k := by rw [h2, one_pow, one_mul]
  refine ⟨hterm, fun h1 hsum => h1 ?_⟩
  have ht := hsum.tendsto_atTop_zero
  have hc : Filter.Tendsto (fun _ : ℕ => (1 / 2 : ℂ) ^ k • (1 : Matrix n n ℂ)) Filter.atTop (nhds 0) :=
    ht.congr hterm
  have h0 : (1 / 2 : ℂ) ^ k • (1 : Matrix n n ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  calc (1 : Matrix n n ℂ) = (2 : ℂ) ^ k • ((1 / 2 : ℂ) ^ k • (1 : Matrix n n ℂ)) := by
        rw [smul_smul, h2, one_smul]
    _ = 0 := by rw [h0, smul_zero]

end Labels

section TwoEndsLabels

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- The two first outcomes summed: `∑ tr((P_A(ε) ⊗ P_{A'}(ε')) R) = tr R`. -/
theorem trace_sum_proj_kron (A : Matrix n n ℂ) (A' : Matrix n' n' ℂ) (R : Matrix (n × n') (n × n') ℂ) :
    ∑ ε : Bool, ∑ ε' : Bool, Matrix.trace ((proj A ε ⊗ₖ proj A' ε') * R) = Matrix.trace R := by
  have h : ∑ ε : Bool, ∑ ε' : Bool, proj A ε ⊗ₖ proj A' ε' = (1 : Matrix (n × n') (n × n') ℂ) := by
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, ← Matrix.kronecker_add, ← Matrix.kronecker_add,
      ← Matrix.add_kronecker, proj_true_add_false, proj_true_add_false, Matrix.one_kronecker_one]
  calc ∑ ε : Bool, ∑ ε' : Bool, Matrix.trace ((proj A ε ⊗ₖ proj A' ε') * R)
      = Matrix.trace ((∑ ε : Bool, ∑ ε' : Bool, proj A ε ⊗ₖ proj A' ε') * R) := by
        simp only [Finset.sum_mul, Matrix.trace_sum]
    _ = Matrix.trace R := by rw [h, Matrix.one_mul]

/-- **Statement 17, the term of `(r, r')`**: with `r` rejected blocks at the first end and `r'` at the second,
summed over the rejected blocks and the two first outcomes, the weight on a joint matrix `R` is the product of the
two weights of statement 14 times `tr R`. -/
theorem two_ends_term {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') {k k' : ℕ} (S : Finset (Fin k → Bool)) (S' : Finset (Fin k' → Bool))
    (c : Fin k → Bool) (c' : Fin k' → Bool) (R : Matrix (n × n') (n × n') ℂ) (r r' : ℕ) :
    ∑ bs : Fin r → {b : Fin k → Bool // b ∉ S}, ∑ bs' : Fin r' → {b : Fin k' → Bool // b ∉ S'},
      ∑ ε : Bool, ∑ ε' : Bool,
        Matrix.trace ((word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c')) * R *
          (word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c'))ᴴ) =
      ((2 ^ k - S.card : ℕ) : ℂ) ^ r * (1 / 2 : ℂ) ^ (k * (r + 1)) *
        (((2 ^ k' - S'.card : ℕ) : ℂ) ^ r' * (1 / 2 : ℂ) ^ (k' * (r' + 1))) * Matrix.trace R := by
  have h1 : ∀ (bs : Fin r → {b : Fin k → Bool // b ∉ S}) (bs' : Fin r' → {b : Fin k' → Bool // b ∉ S'}),
      ∑ ε : Bool, ∑ ε' : Bool,
        Matrix.trace ((word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c')) * R *
          (word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c'))ᴴ) =
      (1 / 2 : ℂ) ^ (k * (r + 1)) * (1 / 2 : ℂ) ^ (k' * (r' + 1)) * Matrix.trace R := by
    intro bs bs'
    simp only [two_ends_trace hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh', length_blocks]
    rw [← trace_sum_proj_kron A A' R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.mul_sum]
  simp only [h1, Finset.sum_const, Finset.card_univ, card_rejected_seqs, nsmul_eq_mul, Nat.cast_pow]
  ring

/-- **Statement 17. The two ends.** For two pairs of anticommuting tests, sets `S`, `S'` of specified strings
and two accepted blocks `c`, `c'`, summed over the numbers of rejected blocks at the two ends, the weight of the
pair of labels on EVERY joint matrix `R`, entangled or not, is `tr R / (|S| |S'|)`: it does not depend on the
pair. -/
theorem two_ends_labels {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') {k k' : ℕ} (S : Finset (Fin k → Bool)) (S' : Finset (Fin k' → Bool))
    (hS : 1 ≤ S.card) (hS' : 1 ≤ S'.card) (c : Fin k → Bool) (c' : Fin k' → Bool)
    (R : Matrix (n × n') (n × n') ℂ) :
    HasSum (fun p : ℕ × ℕ => ∑ bs : Fin p.1 → {b : Fin k → Bool // b ∉ S},
        ∑ bs' : Fin p.2 → {b : Fin k' → Bool // b ∉ S'}, ∑ ε : Bool, ∑ ε' : Bool,
          Matrix.trace ((word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c')) * R *
            (word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c'))ᴴ))
      (Matrix.trace R / ((S.card : ℂ) * (S'.card : ℂ))) := by
  have hF := series_real hS (card_le_two_pow S)
  have hG := series_real hS' (card_le_two_pow S')
  have hFG := Summable.mul_of_nonneg hF.summable hG.summable
    (fun r => series_term_nonneg _ _ r) (fun r => series_term_nonneg _ _ r)
  have h := (Complex.hasSum_ofReal.2 (hF.mul hG hFG)).mul_right (Matrix.trace R)
  convert h using 1
  · funext p
    rw [two_ends_term hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' S S' c c' R p.1 p.2]
    push_cast
    ring
  · push_cast
    ring

/-- **Statement 18. The hypothesis of `DetectionRecords.ends_const` for `N` labels.** With `N = |S| = |S'|`
specified strings at each end, numbered by `e`, `e'`, the weight `m y z` of the pair of labels `(y, z)` (the real
part of the sum of statement 17 at `c = e y`, `c' = e' z`) is `Re tr R / N²` for every pair; it is kept by the
renamings of each end, its total is `Re tr R`, and with the total `a²` the sums over equal and over unequal
labels are the two traces with the uniform end of `N` labels. -/
theorem n_labels_ends_const {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') {k k' : ℕ} (S : Finset (Fin k → Bool)) (S' : Finset (Fin k' → Bool)) {N : ℕ}
    (hN : 1 ≤ N) (hS : S.card = N) (hS' : S'.card = N) (e : Fin N ≃ S) (e' : Fin N ≃ S')
    (R : Matrix (n × n') (n × n') ℂ) :
    let m : Fin N → Fin N → ℝ := fun y z =>
      (∑' p : ℕ × ℕ, ∑ bs : Fin p.1 → {b : Fin k → Bool // b ∉ S},
        ∑ bs' : Fin p.2 → {b : Fin k' → Bool // b ∉ S'}, ∑ ε : Bool, ∑ ε' : Bool,
          Matrix.trace ((word A B (ε :: blocks bs (e y).1) ⊗ₖ word A' B' (ε' :: blocks bs' (e' z).1)) * R *
            (word A B (ε :: blocks bs (e y).1) ⊗ₖ word A' B' (ε' :: blocks bs' (e' z).1))ᴴ)).re
    (∀ y z, m y z = (Matrix.trace R).re / (N : ℝ) ^ 2) ∧
      (∀ (σ σ' : Equiv.Perm (Fin N)) y z, m (σ y) (σ' z) = m y z) ∧
      ∑ y, ∑ z, m y z = (Matrix.trace R).re ∧
      ∀ a : ℝ, (Matrix.trace R).re = a ^ 2 →
        ∑ y, m y y = Matrix.trace (EndpointWeights.plusEffect N ℝ *
            (EndpointWeights.uniformEnd N a ⊗ₖ EndpointWeights.uniformEnd N a)) ∧
          ∑ y, ∑ z, (if y = z then 0 else m y z) = Matrix.trace ((1 - EndpointWeights.plusEffect N ℝ) *
            (EndpointWeights.uniformEnd N a ⊗ₖ EndpointWeights.uniformEnd N a)) := by
  intro m
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : ∀ y z, m y z = (Matrix.trace R).re / (N : ℝ) ^ 2 := by
    intro y z
    have h := (two_ends_labels hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' S S' (by omega) (by omega)
      (e y).1 (e' z).1 R).tsum_eq
    simp only [m]
    rw [h, hS, hS']
    have e2 : Matrix.trace R / ((N : ℂ) * (N : ℂ)) = (((1 : ℝ) / (N : ℝ) ^ 2 : ℝ) : ℂ) * Matrix.trace R := by
      push_cast
      ring
    rw [e2, Complex.re_ofReal_mul]
    ring
  have hinv : ∀ (σ σ' : Equiv.Perm (Fin N)) y z, m (σ y) (σ' z) = m y z :=
    fun σ σ' y z => by rw [hm, hm]
  have htot : ∑ y, ∑ z, m y z = (Matrix.trace R).re := by
    simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN0
    calc (N : ℝ) * ((N : ℝ) * ((Matrix.trace R).re / (N : ℝ) ^ 2))
        = (Matrix.trace R).re * ((N : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
      _ = (Matrix.trace R).re := by rw [div_self hN2, mul_one]
  exact ⟨hm, hinv, htot, fun a ha => DetectionRecords.ends_sums m hinv a (htot.trans ha)⟩

/-- **Statement 19. The ten labels**: statement 18 at `k = 4`, `N = 10`, for every ten of the sixteen strings
of four outcomes at each end: each of the hundred pairs of labels has `1/100` of the total, and the two sums are
the two traces with `EndpointWeights.uniformEnd 10 a`. -/
theorem ten_labels {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') (S S' : Finset (Fin 4 → Bool)) (hS : S.card = 10) (hS' : S'.card = 10)
    (e : Fin 10 ≃ S) (e' : Fin 10 ≃ S') (R : Matrix (n × n') (n × n') ℂ) :
    let m : Fin 10 → Fin 10 → ℝ := fun y z =>
      (∑' p : ℕ × ℕ, ∑ bs : Fin p.1 → {b : Fin 4 → Bool // b ∉ S},
        ∑ bs' : Fin p.2 → {b : Fin 4 → Bool // b ∉ S'}, ∑ ε : Bool, ∑ ε' : Bool,
          Matrix.trace ((word A B (ε :: blocks bs (e y).1) ⊗ₖ word A' B' (ε' :: blocks bs' (e' z).1)) * R *
            (word A B (ε :: blocks bs (e y).1) ⊗ₖ word A' B' (ε' :: blocks bs' (e' z).1))ᴴ)).re
    (∀ y z, m y z = (Matrix.trace R).re / 100) ∧
      (∀ (σ σ' : Equiv.Perm (Fin 10)) y z, m (σ y) (σ' z) = m y z) ∧
      ∑ y, ∑ z, m y z = (Matrix.trace R).re ∧
      ∀ a : ℝ, (Matrix.trace R).re = a ^ 2 →
        ∑ y, m y y = Matrix.trace (EndpointWeights.plusEffect 10 ℝ *
            (EndpointWeights.uniformEnd 10 a ⊗ₖ EndpointWeights.uniformEnd 10 a)) ∧
          ∑ y, ∑ z, (if y = z then 0 else m y z) = Matrix.trace ((1 - EndpointWeights.plusEffect 10 ℝ) *
            (EndpointWeights.uniformEnd 10 a ⊗ₖ EndpointWeights.uniformEnd 10 a)) := by
  have h := n_labels_ends_const hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' S S' (by norm_num) hS hS' e e' R
  rw [show ((10 : ℕ) : ℝ) ^ 2 = 100 by norm_num] at h
  exact h

/-- **Statement 20.** The effect of a label among `n` (16), the two ends (17) and the ten labels (19), in one
theorem. -/
theorem n_labels {A B : Matrix n n ℂ} {A' B' : Matrix n' n' ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) (hAh : Aᴴ = A) (hBh : Bᴴ = B)
    (hA' : A' * A' = 1) (hB' : B' * B' = 1) (hAB' : A' * B' = -(B' * A')) (hAh' : A'ᴴ = A')
    (hBh' : B'ᴴ = B') :
    (∀ (k : ℕ) (S : Finset (Fin k → Bool)), 1 ≤ S.card → ∀ c : Fin k → Bool,
      HasSum (fun r : ℕ => ∑ bs : Fin r → {b : Fin k → Bool // b ∉ S}, ∑ ε : Bool,
          (word A B (ε :: blocks bs c))ᴴ * word A B (ε :: blocks bs c))
        ((1 / (S.card : ℂ)) • (1 : Matrix n n ℂ)) ∧
      ∀ ρ : Matrix n n ℂ, HasSum (fun r : ℕ => ∑ bs : Fin r → {b : Fin k → Bool // b ∉ S}, ∑ ε : Bool,
          Matrix.trace (word A B (ε :: blocks bs c) * ρ * (word A B (ε :: blocks bs c))ᴴ))
        (Matrix.trace ρ / (S.card : ℂ))) ∧
    (∀ (k k' : ℕ) (S : Finset (Fin k → Bool)) (S' : Finset (Fin k' → Bool)), 1 ≤ S.card → 1 ≤ S'.card →
      ∀ (c : Fin k → Bool) (c' : Fin k' → Bool) (R : Matrix (n × n') (n × n') ℂ),
        HasSum (fun p : ℕ × ℕ => ∑ bs : Fin p.1 → {b : Fin k → Bool // b ∉ S},
            ∑ bs' : Fin p.2 → {b : Fin k' → Bool // b ∉ S'}, ∑ ε : Bool, ∑ ε' : Bool,
              Matrix.trace ((word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c')) * R *
                (word A B (ε :: blocks bs c) ⊗ₖ word A' B' (ε' :: blocks bs' c'))ᴴ))
          (Matrix.trace R / ((S.card : ℂ) * (S'.card : ℂ)))) ∧
    (∀ (S S' : Finset (Fin 4 → Bool)), S.card = 10 → S'.card = 10 →
      ∀ (e : Fin 10 ≃ S) (e' : Fin 10 ≃ S') (R : Matrix (n × n') (n × n') ℂ),
        let m : Fin 10 → Fin 10 → ℝ := fun y z =>
          (∑' p : ℕ × ℕ, ∑ bs : Fin p.1 → {b : Fin 4 → Bool // b ∉ S},
            ∑ bs' : Fin p.2 → {b : Fin 4 → Bool // b ∉ S'}, ∑ ε : Bool, ∑ ε' : Bool,
              Matrix.trace ((word A B (ε :: blocks bs (e y).1) ⊗ₖ word A' B' (ε' :: blocks bs' (e' z).1)) *
                R * (word A B (ε :: blocks bs (e y).1) ⊗ₖ word A' B' (ε' :: blocks bs' (e' z).1))ᴴ)).re
        (∀ y z, m y z = (Matrix.trace R).re / 100) ∧
          (∀ (σ σ' : Equiv.Perm (Fin 10)) y z, m (σ y) (σ' z) = m y z) ∧
          ∑ y, ∑ z, m y z = (Matrix.trace R).re ∧
          ∀ a : ℝ, (Matrix.trace R).re = a ^ 2 →
            ∑ y, m y y = Matrix.trace (EndpointWeights.plusEffect 10 ℝ *
                (EndpointWeights.uniformEnd 10 a ⊗ₖ EndpointWeights.uniformEnd 10 a)) ∧
              ∑ y, ∑ z, (if y = z then 0 else m y z) = Matrix.trace ((1 - EndpointWeights.plusEffect 10 ℝ) *
                (EndpointWeights.uniformEnd 10 a ⊗ₖ EndpointWeights.uniformEnd 10 a))) :=
  ⟨fun _ S hS c => label_effect hA hB hAB hAh hBh S hS c,
    fun _ _ S S' hS hS' c c' R => two_ends_labels hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' S S' hS hS' c c' R,
    fun S S' hS hS' e e' R => ten_labels hA hB hAB hAh hBh hA' hB' hAB' hAh' hBh' S S' hS hS' e e' R⟩

end TwoEndsLabels

end

end ClosedDescription.SeparateLabels
