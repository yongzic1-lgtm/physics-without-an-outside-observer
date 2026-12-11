import Mathlib
import Problem.Words
import Problem.PairDefs
import Problem.FirstSteps
import Problem.Charges

/-!
# Endpoint and first-return weights, II: which steps distinguish the frames

A turn enters the origin along `k` and leaves along `h`; `C = [5] ∖ {h, k}` are its three other lines.
The four markings are `∅`, `{h}`, `{h, k}`, `C` (`marking`, `card_marking`).

* The rotations of the steps: `[γ_s γ_t, γ_r] = 2(δ_tr γ_s - δ_sr γ_t)` for any five letters with the
  relations of the frame (`comm_pair_letter`), in particular for the explicit frame
  (`comm_pair_letter_frame`).
* The four spaces of generators `R₀`, `R₁`, `R₂`, `R₃` of the four markings (`R0`, `R1`, `R2`, `R3`,
  given here by their definitions; they belong to the markings) and the three sets that the turn distinguishes,
  `{h}`, `{k}`, `C` (`turnSet`).
* The reading on `J` is unchanged under a generator `X` exactly when `X V_J ⊆ V_J` and `Tr(X|V_J) = 0`
  (`FixesReading`, the criterion for the oriented volume of `J`). The tests (`genR2_mulVec_h`, ...) and the
  sets fixed by every element: `R₃`: `{h}`, `{k}`, `C`; `R₂`: `{h}`; `R₁`, `R₀`: none
  (`leaves_R3`, `leaves_R2`, `leaves_R1`, `leaves_R0`).
* Hence the transitions left unchanged: all `296` for `R₃`, the `60` along `h` for `R₂`, none for `R₁`,
  `R₀` (`unchangedTurns`, `mem_unchangedTurns_three` to `mem_unchangedTurns_zero`,
  `card_unchangedTurns`).
* The comparison within the pair: the charge is `0` on `o` and `-q_j` on `e_j` (`charge_on_pair`),
  `|⟨ξ_j|e^{iθQ}|ξ_j⟩|² = (1 + cos θq_j)/2` (`comparison_return`), certain for every `θ` exactly on
  `h` (`return_certain_iff`).
* The spans swept out by the marked directions and their parity (`markedLines`, `R1_preserves_hk`,
  `R2_preserves_hk`, `R3_preserves_hk`, `R3_preserves_C`), the reversal `qᵀq = 1 - 2P` with
  determinant `(-1)^{|S|}` (`reversal_eq`, `det_reversal`).
-/

namespace ClosedDescription.EndpointWeights

open Matrix Finset

noncomputable section

/-! ## The four markings of a turn -/

/-- The three lines of a turn other than `h` and `k`. -/
def lineC (h k : Fin 5) : Finset (Fin 5) := univ \ {h, k}

/-- **The thing studied**: the four markings of the turn entering along `k` and leaving along `h`:
`∅`, `{h}`, `{h, k}`, `C`. -/
def marking (h k : Fin 5) : Fin 4 → Finset (Fin 5) := ![∅, {h}, {h, k}, lineC h k]

/-- `d = |D|`: the markings have `0, 1, 2, 3` lines. -/
theorem card_marking : ∀ h k : Fin 5, h ≠ k → ∀ d : Fin 4, (marking h k d).card = (d : ℕ) := by
  decide +kernel

theorem card_lineC : ∀ h k : Fin 5, h ≠ k → (lineC h k).card = 3 := by decide +kernel

theorem mem_lineC {h k a : Fin 5} : a ∈ lineC h k ↔ a ≠ h ∧ a ≠ k := by
  simp [lineC]

/-! ## The rotation of two steps -/

/-- **`[γ_s γ_t, γ_r] = 2(δ_tr γ_s - δ_sr γ_t)`** for letters with `γ_s γ_t + γ_t γ_s = 2 δ_st`. -/
theorem comm_pair_letter {A : Type*} [Ring A] {ι : Type*} [DecidableEq ι] (γ : ι → A)
    (hγ : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) (s t r : ι) :
    γ s * γ t * γ r - γ r * (γ s * γ t) =
      2 * ((if t = r then γ s else 0) - (if s = r then γ t else 0)) := by
  have e : γ s * γ t * γ r - γ r * (γ s * γ t) =
      γ s * (γ t * γ r + γ r * γ t) - (γ s * γ r + γ r * γ s) * γ t := by noncomm_ring
  rw [e, hγ t r, hγ s r]
  split_ifs <;> noncomm_ring

/-- The same for the explicit frame. -/
theorem comm_pair_letter_frame (s t r : Fin 5) :
    Problem.Pair.γ s * Problem.Pair.γ t * Problem.Pair.γ r -
        Problem.Pair.γ r * (Problem.Pair.γ s * Problem.Pair.γ t) =
      2 * ((if t = r then Problem.Pair.γ s else 0) - (if s = r then Problem.Pair.γ t else 0)) :=
  comm_pair_letter Problem.Pair.γ Problem.Pair.P3c_relations s t r

/-! ## The generators of the four markings -/

/-- `E_st - E_ts`, the generators of `R₀ = 𝔰𝔬(5)`. -/
def genR0 (s t : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.single s t 1 - Matrix.single t s 1

/-- `E_kh - E_hk`. -/
def genR1a (h k : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.single k h 1 - Matrix.single h k 1

/-- `i(E_hk + E_kh)`. -/
def genR1b (h k : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  Complex.I • (Matrix.single h k 1 + Matrix.single k h 1)

/-- `i(4E_hh - Σ_{t≠h} E_tt)`. -/
def genR1c (h : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  Complex.I • Matrix.diagonal fun t => if t = h then 4 else -1

/-- `i(E_kk - ⅓ Σ_{a∈C} E_aa)`, the generator of `R₂`. -/
def genR2 (h k : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  Complex.I • Matrix.diagonal fun t => if t = h then 0 else if t = k then 1 else -1 / 3

/-- `R₀ = span_ℝ {E_st - E_ts}`. -/
def R0 : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) := Submodule.span ℝ {X | ∃ s t, X = genR0 s t}

/-- `R₁ = span_ℝ {E_kh - E_hk, i(E_hk + E_kh), i(4E_hh - Σ_{t≠h} E_tt)}`. -/
def R1 (h k : Fin 5) : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) :=
  Submodule.span ℝ {genR1a h k, genR1b h k, genR1c h}

/-- `R₂ = ℝ i(E_kk - ⅓ Σ_{a∈C} E_aa)`. -/
def R2 (h k : Fin 5) : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) := Submodule.span ℝ {genR2 h k}

/-- `R₃ = {X : X† = -X, Tr X = 0, X ε_h = X ε_k = 0, X V_C ⊆ V_C}`. -/
def R3 (h k : Fin 5) : Set (Matrix (Fin 5) (Fin 5) ℂ) :=
  {X | Xᴴ = -X ∧ trace X = 0 ∧ (∀ i, X i h = 0) ∧ (∀ i, X i k = 0) ∧
    ∀ a ∈ lineC h k, ∀ r ∉ lineC h k, X r a = 0}

/-- **The three sets the turn distinguishes**: `{h}` for `s = h`, `{k}` for `s = k`, `C` otherwise. -/
def turnSet (h k s : Fin 5) : Finset (Fin 5) :=
  if s = h then {h} else if s = k then {k} else lineC h k

/-! ## The criterion -/

/-- **The reading on `J` is unchanged under the generator `X`**: `X V_J ⊆ V_J` and `Tr(X|V_J) = 0`
(the criterion for the oriented volume of `J`). -/
def FixesReading (X : Matrix (Fin 5) (Fin 5) ℂ) (J : Finset (Fin 5)) : Prop :=
  (∀ j ∈ J, ∀ r ∉ J, X r j = 0) ∧ ∑ j ∈ J, X j j = 0

/-- The generators that leave the reading on `J` unchanged form a real space. -/
def fixSub (J : Finset (Fin 5)) : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) where
  carrier := {X | FixesReading X J}
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨fun j hj r hr => ?_, ?_⟩
    · simp [hX1 j hj r hr, hY1 j hj r hr]
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, hX2, hY2, add_zero]
  zero_mem' := ⟨fun _ _ _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX1, hX2⟩
    refine ⟨fun j hj r hr => ?_, ?_⟩
    · simp [hX1 j hj r hr]
    · simp only [Matrix.smul_apply, ← Finset.smul_sum, hX2, smul_zero]

theorem mem_fixSub {X : Matrix (Fin 5) (Fin 5) ℂ} {J : Finset (Fin 5)} :
    X ∈ fixSub J ↔ FixesReading X J := Iff.rfl

/-- The matrices that preserve `V_J` form a real space. -/
def presSub (J : Finset (Fin 5)) : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℂ) where
  carrier := {X | ∀ j ∈ J, ∀ r ∉ J, X r j = 0}
  add_mem' := by
    rintro X Y hX hY j hj r hr
    simp [hX j hj r hr, hY j hj r hr]
  zero_mem' := fun _ _ _ _ => rfl
  smul_mem' := by
    rintro c X hX j hj r hr
    simp [hX j hj r hr]

/-! ### The tests -/

theorem genR2_apply (h k i j : Fin 5) :
    genR2 h k i j = if i = j then Complex.I * (if i = h then 0 else if i = k then 1 else -1 / 3)
      else 0 := by
  simp only [genR2, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

theorem genR1c_apply (h i j : Fin 5) :
    genR1c h i j = if i = j then Complex.I * (if i = h then 4 else -1) else 0 := by
  simp only [genR1c, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `R₂`: `X ε_h = 0`. -/
theorem genR2_mulVec_h (h k : Fin 5) : genR2 h k *ᵥ Pi.single h 1 = 0 := by
  rw [mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, Pi.zero_apply, genR2_apply]
  split_ifs <;> simp_all

/-- `R₂`: `X ε_k = i ε_k`. -/
theorem genR2_mulVec_k (h k : Fin 5) (hk : h ≠ k) :
    genR2 h k *ᵥ Pi.single k 1 = Complex.I • Pi.single k 1 := by
  rw [mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, genR2_apply]
  by_cases hi : i = k
  · subst hi
    simp [Ne.symm hk]
  · simp [hi]

theorem sum_lineC_const (h k : Fin 5) (hk : h ≠ k) (f : Fin 5 → ℂ) (c : ℂ)
    (hf : ∀ a ∈ lineC h k, f a = c) : ∑ a ∈ lineC h k, f a = 3 * c := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, card_lineC h k hk]
  simp

/-- `R₂`: `Tr(X|V_C) = -i`. -/
theorem genR2_trace_C (h k : Fin 5) (hk : h ≠ k) :
    ∑ a ∈ lineC h k, genR2 h k a a = -Complex.I := by
  rw [sum_lineC_const h k hk _ (Complex.I * (-1 / 3))]
  · ring
  · intro a ha
    obtain ⟨h1, h2⟩ := mem_lineC.1 ha
    simp [genR2_apply, h1, h2]

/-- `R₁`: `(E_kh - E_hk) ε_h = ε_k`. -/
theorem genR1a_mulVec_h (h k : Fin 5) (hk : h ≠ k) :
    genR1a h k *ᵥ Pi.single h 1 = Pi.single k 1 := by
  rw [mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, genR1a, Matrix.sub_apply, Matrix.single_apply, Pi.single_apply]
  by_cases hi : i = k
  · subst hi; simp [hk]
  · simp [hi, Ne.symm hi, Ne.symm hk]

/-- `R₁`: `(E_kh - E_hk) ε_k = -ε_h`. -/
theorem genR1a_mulVec_k (h k : Fin 5) (hk : h ≠ k) :
    genR1a h k *ᵥ Pi.single k 1 = -Pi.single h 1 := by
  rw [mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, genR1a, Matrix.sub_apply, Matrix.single_apply, Pi.neg_apply,
    Pi.single_apply]
  by_cases hi : i = h
  · subst hi; simp [Ne.symm hk]
  · simp [hi, Ne.symm hi, hk]

/-- `R₁`: `Tr[i(4E_hh - Σ_{t≠h} E_tt)|V_C] = -3i`. -/
theorem genR1c_trace_C (h k : Fin 5) (hk : h ≠ k) :
    ∑ a ∈ lineC h k, genR1c h a a = -3 * Complex.I := by
  rw [sum_lineC_const h k hk _ (Complex.I * (-1))]
  · ring
  · intro a ha
    obtain ⟨h1, -⟩ := mem_lineC.1 ha
    simp [genR1c_apply, h1]

/-- `R₀`: `(E_st - E_ts) ε_t = ε_s` for `s ≠ t`. -/
theorem genR0_mulVec (s t : Fin 5) (hst : s ≠ t) : genR0 s t *ᵥ Pi.single t 1 = Pi.single s 1 := by
  rw [mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, genR0, Matrix.sub_apply, Matrix.single_apply, Pi.single_apply]
  by_cases hi : i = s
  · subst hi; simp [hst]
  · simp [hi, Ne.symm hi, hst]

theorem sum_univ_split (h k : Fin 5) (hk : h ≠ k) (f : Fin 5 → ℂ) :
    ∑ i, f i = f h + f k + ∑ a ∈ lineC h k, f a := by
  rw [← Finset.sum_add_sum_compl ({h, k} : Finset (Fin 5)), Finset.sum_pair hk]
  congr 1
  try simp [lineC, Finset.compl_eq_univ_sdiff]

/-- `R₃`: `X = 0` on `V_hk`, `X V_C ⊆ V_C`, `Tr(X|V_C) = 0`. -/
theorem R3_tests (h k : Fin 5) (hk : h ≠ k) (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : X ∈ R3 h k) :
    (∀ i, X i h = 0) ∧ (∀ i, X i k = 0) ∧ (∀ a ∈ lineC h k, ∀ r ∉ lineC h k, X r a = 0) ∧
      ∑ a ∈ lineC h k, X a a = 0 := by
  obtain ⟨-, htr, hh, hk', hC⟩ := hX
  refine ⟨hh, hk', hC, ?_⟩
  have h1 := sum_univ_split h k hk (fun i => X i i)
  simp only at h1
  have h2 : trace X = ∑ i, X i i := rfl
  rw [h2, h1, hh h, hk' k] at htr
  simpa using htr

/-! ### The sets fixed by every generator -/

theorem fixes_single_of_col {X : Matrix (Fin 5) (Fin 5) ℂ} {j : Fin 5} (h : ∀ i, X i j = 0) :
    FixesReading X {j} :=
  ⟨fun j' hj' r _ => by rw [Finset.mem_singleton.1 hj']; exact h r, by simp [h j]⟩

/-- **`R₃` leaves `{h}`, `{k}` and `C` unchanged.** -/
theorem leaves_R3 (h k : Fin 5) (hk : h ≠ k) (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : X ∈ R3 h k) :
    FixesReading X {h} ∧ FixesReading X {k} ∧ FixesReading X (lineC h k) := by
  obtain ⟨hh, hk', hC, htr⟩ := R3_tests h k hk X hX
  exact ⟨fixes_single_of_col hh, fixes_single_of_col hk', hC, htr⟩

theorem genR2_fixes_h (h k : Fin 5) : FixesReading (genR2 h k) {h} := by
  refine ⟨fun j hj r hr => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 hj] at *
    have : r ≠ h := fun e => hr (Finset.mem_singleton.2 e)
    simp [genR2_apply, this]
  · simp [genR2_apply]

/-- **`R₂` leaves `{h}` unchanged, and neither `{k}` nor `C`.** -/
theorem leaves_R2 (h k : Fin 5) (hk : h ≠ k) :
    (∀ X ∈ R2 h k, FixesReading X {h}) ∧ ¬ (∀ X ∈ R2 h k, FixesReading X {k}) ∧
      ¬ (∀ X ∈ R2 h k, FixesReading X (lineC h k)) := by
  have hmem : genR2 h k ∈ R2 h k := Submodule.subset_span (Set.mem_singleton _)
  refine ⟨fun X hX => ?_, fun hall => ?_, fun hall => ?_⟩
  · have hle : R2 h k ≤ fixSub {h} := by
      rw [R2, Submodule.span_le, Set.singleton_subset_iff]
      exact genR2_fixes_h h k
    exact hle hX
  · have := (hall _ hmem).2
    simp [genR2_apply, Ne.symm hk] at this
  · have := (hall _ hmem).2
    rw [genR2_trace_C h k hk] at this
    exact Complex.I_ne_zero (neg_eq_zero.1 this)

/-- **`R₁` leaves none of `{h}`, `{k}`, `C` unchanged.** -/
theorem leaves_R1 (h k : Fin 5) (hk : h ≠ k) :
    ¬ (∀ X ∈ R1 h k, FixesReading X {h}) ∧ ¬ (∀ X ∈ R1 h k, FixesReading X {k}) ∧
      ¬ (∀ X ∈ R1 h k, FixesReading X (lineC h k)) := by
  have ha : genR1a h k ∈ R1 h k := Submodule.subset_span (by simp)
  have hc : genR1c h ∈ R1 h k := Submodule.subset_span (by simp)
  refine ⟨fun hall => ?_, fun hall => ?_, fun hall => ?_⟩
  · have := (hall _ ha).1 h (Finset.mem_singleton_self h) k (by simpa using Ne.symm hk)
    simp [genR1a, Matrix.single_apply, Ne.symm hk, hk] at this
  · have := (hall _ ha).1 k (Finset.mem_singleton_self k) h (by simpa using hk)
    simp [genR1a, Matrix.single_apply, Ne.symm hk, hk] at this
  · have := (hall _ hc).2
    rw [genR1c_trace_C h k hk] at this
    have h3 : (3 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact h3 (by linear_combination -this)

/-- **`R₀` leaves none of `{h}`, `{k}`, `C` unchanged.** -/
theorem leaves_R0 (h k : Fin 5) (hk : h ≠ k) :
    ¬ (∀ X ∈ R0, FixesReading X {h}) ∧ ¬ (∀ X ∈ R0, FixesReading X {k}) ∧
      ¬ (∀ X ∈ R0, FixesReading X (lineC h k)) := by
  have hg : ∀ s t, genR0 s t ∈ R0 := fun s t => Submodule.subset_span ⟨s, t, rfl⟩
  have hentry : ∀ s t : Fin 5, s ≠ t → genR0 s t s t = 1 := fun s t hst => by
    simp [genR0, Matrix.single_apply, hst]
  refine ⟨fun hall => ?_, fun hall => ?_, fun hall => ?_⟩
  · have := (hall _ (hg k h)).1 h (Finset.mem_singleton_self h) k (by simpa using Ne.symm hk)
    rw [hentry k h (Ne.symm hk)] at this
    exact one_ne_zero this
  · have := (hall _ (hg h k)).1 k (Finset.mem_singleton_self k) h (by simpa using hk)
    rw [hentry h k hk] at this
    exact one_ne_zero this
  · obtain ⟨a, ha⟩ : (lineC h k).Nonempty := by
      rw [← Finset.card_pos, card_lineC h k hk]; norm_num
    have hah : a ≠ h := (mem_lineC.1 ha).1
    have hhC : h ∉ lineC h k := fun e => (mem_lineC.1 e).1 rfl
    have := (hall _ (hg h a)).1 a ha h hhC
    rw [hentry h a (Ne.symm hah)] at this
    exact one_ne_zero this

theorem distinct_sets : ∀ h k : Fin 5, h ≠ k →
    ({h} : Finset (Fin 5)) ≠ {k} ∧ ({h} : Finset (Fin 5)) ≠ lineC h k ∧
      ({k} : Finset (Fin 5)) ≠ lineC h k := by
  decide +kernel

theorem turnSet_cases (h k s : Fin 5) : turnSet h k s = {h} ∨ turnSet h k s = {k} ∨
    turnSet h k s = lineC h k := by
  unfold turnSet
  split_ifs <;> simp

/-! ## The transitions left unchanged -/

/-- The retained transitions along whose departure every generator of `R_d` leaves the reading
unchanged: all for `d = 3`, those along `h` for `d = 2`, none for `d = 0, 1`. -/
def unchangedTurns (h : Fin 5) (d : Fin 4) : Finset (Problem.Graph.Flag × Fin 5) :=
  (Problem.FirstSteps.firstSteps h).filter fun q => d = 3 ∨ (d = 2 ∧ q.2 = h)

theorem fixes_turnSet_R3 (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    ∀ X ∈ R3 h k, FixesReading X (turnSet h k s) := by
  intro X hX
  obtain ⟨a, b, c⟩ := leaves_R3 h k hk X hX
  rcases turnSet_cases h k s with e | e | e <;> rw [e] <;> assumption

theorem fixes_turnSet_R2_iff (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    (∀ X ∈ R2 h k, FixesReading X (turnSet h k s)) ↔ s = h := by
  obtain ⟨y1, n2, n3⟩ := leaves_R2 h k hk
  unfold turnSet
  by_cases h1 : s = h
  · rw [if_pos h1]; exact iff_of_true y1 h1
  · by_cases h2 : s = k
    · rw [if_neg h1, if_pos h2]; exact iff_of_false n2 h1
    · rw [if_neg h1, if_neg h2]; exact iff_of_false n3 h1

theorem not_fixes_turnSet_R1 (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    ¬ ∀ X ∈ R1 h k, FixesReading X (turnSet h k s) := by
  obtain ⟨n1, n2, n3⟩ := leaves_R1 h k hk
  rcases turnSet_cases h k s with e | e | e <;> rw [e] <;> assumption

theorem not_fixes_turnSet_R0 (h k : Fin 5) (hk : h ≠ k) (s : Fin 5) :
    ¬ ∀ X ∈ R0, FixesReading X (turnSet h k s) := by
  obtain ⟨n1, n2, n3⟩ := leaves_R0 h k hk
  rcases turnSet_cases h k s with e | e | e <;> rw [e] <;> assumption

/-- **The transitions left unchanged by `R₃`** are all the retained ones. -/
theorem mem_unchangedTurns_three (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 3 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R3 h k, FixesReading X (turnSet h k q.2) := by
  rw [unchangedTurns, Finset.mem_filter]
  exact and_congr_right fun _ => iff_of_true (Or.inl rfl) (fixes_turnSet_R3 h k hk q.2)

/-- **… by `R₂` those along `h`.** -/
theorem mem_unchangedTurns_two (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 2 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R2 h k, FixesReading X (turnSet h k q.2) := by
  rw [unchangedTurns, Finset.mem_filter, fixes_turnSet_R2_iff h k hk]
  refine and_congr_right fun _ => ⟨?_, fun e => Or.inr ⟨rfl, e⟩⟩
  rintro (e | ⟨-, e⟩)
  · exact absurd e (by decide)
  · exact e

/-- **… by `R₁` none.** -/
theorem mem_unchangedTurns_one (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 1 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R1 h k, FixesReading X (turnSet h k q.2) := by
  rw [unchangedTurns, Finset.mem_filter]
  refine and_congr_right fun _ => iff_of_false ?_ (not_fixes_turnSet_R1 h k hk q.2)
  rintro (e | ⟨e, -⟩) <;> exact absurd e (by decide)

/-- **… by `R₀` none.** -/
theorem mem_unchangedTurns_zero (h k : Fin 5) (hk : h ≠ k) (q : Problem.Graph.Flag × Fin 5) :
    q ∈ unchangedTurns h 0 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
      ∀ X ∈ R0, FixesReading X (turnSet h k q.2) := by
  rw [unchangedTurns, Finset.mem_filter]
  refine and_congr_right fun _ => iff_of_false ?_ (not_fixes_turnSet_R0 h k hk q.2)
  rintro (e | ⟨e, -⟩) <;> exact absurd e (by decide)

/-- **`R₃` leaves all `M = 296` transitions, `R₂` the `M_h = 60` along `h`, `R₁` and `R₀` none.** -/
theorem card_unchangedTurns (h : Fin 5) :
    (unchangedTurns h 3).card = 296 ∧ (unchangedTurns h 2).card = 60 ∧
      (unchangedTurns h 1).card = 0 ∧ (unchangedTurns h 0).card = 0 := by
  obtain ⟨-, h296, hs⟩ := Problem.FirstSteps.P12a_counts h
  have h60 := hs h
  rw [if_pos rfl] at h60
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold unchangedTurns
    rw [Finset.filter_true_of_mem (fun q _ => Or.inl rfl), h296]
  · unfold unchangedTurns
    rw [← h60]
    congr 1
    try (ext q; simp)
  · unfold unchangedTurns
    simp
  · unfold unchangedTurns
    simp

/-- The counts along each line: `M_s = 16·4 - 4 - [s ≠ h]`. -/
theorem count_formula (h s : Fin 5) :
    ((Problem.FirstSteps.firstSteps h).filter fun q => q.2 = s).card =
      16 * 4 - 4 - (if s ≠ h then 1 else 0) := by
  rw [(Problem.FirstSteps.P12a_counts h).2.2 s]
  by_cases hs : s = h <;> simp [hs]

/-! ## The comparison within the pair -/

/-- Six times the charge of a line: `q_h = 0`, `q_k = 1`, `q_a = -1/3` on `C`. -/
def sixLineCharge (h k t : Fin 5) : ℤ := if t = h then 0 else if t = k then 6 else -2

/-- The charge of a line. -/
def lineCharge (h k t : Fin 5) : ℚ := sixLineCharge h k t / 6

/-- **The charge has the eigenvalues `0` on `o` and `-q_j` on `e_j`** (`e_j` is the joint outcome
`[5] ∖ {j}`; `6Q` of `Problem.Charges`). -/
theorem charge_on_pair : ∀ h k : Fin 5, h ≠ k →
    Problem.Charges.sixQ h k ∅ = 0 ∧
      ∀ j, Problem.Charges.sixQ h k (Finset.univ.erase j) = -sixLineCharge h k j := by
  decide +kernel

theorem star_dot_comm {N : ℕ} (u v : Fin N → ℂ) : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The comparison within the pair**: for `ξ = (Ω + e)/√2` with orthonormal `Ω`, `e` and a rotation
that fixes `Ω` and turns `e` by `e^{-iθq}`, `|⟨ξ|U ξ⟩|² = (1 + cos θq)/2`. -/
theorem comparison_return {N : ℕ} (Ω e : Fin N → ℂ) (hΩ : star Ω ⬝ᵥ Ω = 1)
    (he : star e ⬝ᵥ e = 1) (hΩe : star Ω ⬝ᵥ e = 0) (U : Matrix (Fin N) (Fin N) ℂ) (θ q : ℝ)
    (hUΩ : U *ᵥ Ω = Ω) (hUe : U *ᵥ e = Complex.exp ((-(θ * q) : ℝ) * Complex.I) • e) :
    Complex.normSq (star ((1 / Real.sqrt 2 : ℂ) • (Ω + e)) ⬝ᵥ
        (U *ᵥ ((1 / Real.sqrt 2 : ℂ) • (Ω + e)))) = (1 + Real.cos (θ * q)) / 2 := by
  set w := Complex.exp ((-(θ * q) : ℝ) * Complex.I) with hw
  have heΩ : star e ⬝ᵥ Ω = 0 := by rw [star_dot_comm, hΩe, star_zero]
  have hs2 : (star (1 / Real.sqrt 2 : ℂ)) * (1 / Real.sqrt 2 : ℂ) = 1 / 2 := by
    have : star (1 / Real.sqrt 2 : ℂ) = (1 / Real.sqrt 2 : ℂ) := by
      rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [this, div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hval : star ((1 / Real.sqrt 2 : ℂ) • (Ω + e)) ⬝ᵥ
      (U *ᵥ ((1 / Real.sqrt 2 : ℂ) • (Ω + e))) = (1 + w) / 2 := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, hUΩ, hUe, star_smul, smul_dotProduct,
      dotProduct_smul, star_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hΩ, he, hΩe, heΩ, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hs2]
    ring
  rw [hval]
  have hre : w.re = Real.cos (θ * q) := by
    rw [hw, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : w.im = -Real.sin (θ * q) := by
    rw [hw, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [Complex.normSq_apply]
  simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, hre, him]
  norm_num
  have := Real.sin_sq_add_cos_sq (θ * q)
  nlinarith [this]

/-- **The return is certain for every `θ` exactly when `q = 0`.** -/
theorem return_certain_iff (q : ℝ) : (∀ θ : ℝ, (1 + Real.cos (θ * q)) / 2 = 1) ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have := h (Real.pi / q)
    rw [div_mul_cancel₀ _ hq, Real.cos_pi] at this
    norm_num at this
  · rintro rfl θ
    simp

/-- On the pair, the return is certain for every `θ` exactly on `h`. -/
theorem return_certain_iff_h (h k j : Fin 5) (hk : h ≠ k) :
    (∀ θ : ℝ, (1 + Real.cos (θ * (lineCharge h k j : ℝ))) / 2 = 1) ↔ j = h := by
  rw [return_certain_iff]
  have : (lineCharge h k j : ℝ) = 0 ↔ lineCharge h k j = 0 := by exact_mod_cast Iff.rfl
  rw [this]
  unfold lineCharge sixLineCharge
  by_cases h1 : j = h
  · simp [h1]
  · by_cases h2 : j = k
    · simp [h1, h2]
    · simp [h1, h2]

/-! ## The spans swept out by the marked directions -/

/-- The coordinate lines of the span swept out by the marked directions: `∅`, `{h, k}`, `{h, k}`,
`C`. -/
def markedLines (h k : Fin 5) : Fin 4 → Finset (Fin 5) := ![∅, {h, k}, {h, k}, lineC h k]

/-- `|S_d| = 0, 2, 2, 3` and `(-1)^{|S_d|} = 1, 1, 1, -1`. -/
theorem card_markedLines : ∀ h k : Fin 5, h ≠ k →
    (markedLines h k 0).card = 0 ∧ (markedLines h k 1).card = 2 ∧ (markedLines h k 2).card = 2 ∧
      (markedLines h k 3).card = 3 := by
  decide +kernel

theorem sign_markedLines (h k : Fin 5) (hk : h ≠ k) :
    ((-1 : ℤ) ^ (markedLines h k 0).card, (-1 : ℤ) ^ (markedLines h k 1).card,
      (-1 : ℤ) ^ (markedLines h k 2).card, (-1 : ℤ) ^ (markedLines h k 3).card) = (1, 1, 1, -1) := by
  obtain ⟨c0, c1, c2, c3⟩ := card_markedLines h k hk
  rw [c0, c1, c2, c3]
  norm_num

theorem diag_preserves (f : Fin 5 → ℂ) (J : Finset (Fin 5)) :
    Complex.I • Matrix.diagonal f ∈ presSub J := by
  intro j hj r hr
  have : r ≠ j := fun e => hr (e ▸ hj)
  simp [Matrix.diagonal_apply, this]

/-- `R₁` preserves `V_hk` (and `E_kh - E_hk` takes `h` to `k`). -/
theorem R1_preserves_hk (h k : Fin 5) : ∀ X ∈ R1 h k, X ∈ presSub {h, k} := by
  intro X hX
  have hle : R1 h k ≤ presSub {h, k} := by
    rw [R1, Submodule.span_le]
    intro Y hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl
    · intro j hj r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj hr
      simp [genR1a, Matrix.single_apply, hr.1, hr.2, Ne.symm hr.1, Ne.symm hr.2]
    · intro j hj r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj hr
      simp [genR1b, Matrix.single_apply, hr.1, hr.2, Ne.symm hr.1, Ne.symm hr.2]
    · exact diag_preserves _ _
  exact hle hX

/-- `R₂` preserves `V_hk`. -/
theorem R2_preserves_hk (h k : Fin 5) : ∀ X ∈ R2 h k, X ∈ presSub {h, k} := by
  intro X hX
  have hle : R2 h k ≤ presSub {h, k} := by
    rw [R2, Submodule.span_le, Set.singleton_subset_iff]
    exact diag_preserves _ _
  exact hle hX

/-- `R₃` preserves `V_hk`. -/
theorem R3_preserves_hk (h k : Fin 5) : ∀ X ∈ R3 h k, X ∈ presSub {h, k} := by
  rintro X ⟨-, -, hh, hk, -⟩ j hj r _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact hh r
  · exact hk r

/-- `R₃` preserves `V_C`. -/
theorem R3_preserves_C (h k : Fin 5) : ∀ X ∈ R3 h k, X ∈ presSub (lineC h k) := by
  rintro X ⟨-, -, -, -, hC⟩
  exact hC

/-! ## The reversal on the six antisymmetric coordinates -/

/-- The phase of a marking on the six antisymmetric coordinates, `q = 1 - P_S + c P_S`. -/
noncomputable def qPhase (S : Finset (Fin 6)) (c : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  1 - Problem.Charges.PD S + c • Problem.Charges.PD S

theorem qPhase_eq (S : Finset (Fin 6)) (c : ℂ) :
    qPhase S c = Matrix.diagonal fun i => if i ∈ S then c else 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [qPhase, Problem.Charges.PD, hi]
  · simp [qPhase, Problem.Charges.PD, hij]

/-- **Both participants carry `q` in the same role**: `qᵀ q = 1 - 2 P_S` when `c² = -1`. -/
theorem reversal_eq (S : Finset (Fin 6)) (c : ℂ) (hc : c ^ 2 = -1) :
    (qPhase S c)ᵀ * qPhase S c = 1 - (2 : ℂ) • Problem.Charges.PD S := by
  rw [qPhase_eq, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · simp [Problem.Charges.PD, hi, ← sq, hc]
      norm_num
    · simp [Problem.Charges.PD, hi]
  · simp [Problem.Charges.PD, hij]

/-- **`det(1 - 2 P_S) = (-1)^{|S|}`.** -/
theorem det_reversal (S : Finset (Fin 6)) :
    (1 - (2 : ℂ) • Problem.Charges.PD S).det = (-1) ^ S.card := by
  have h : (1 - (2 : ℂ) • Problem.Charges.PD S) = Matrix.diagonal fun i => if i ∈ S then -1 else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ S <;> simp [Problem.Charges.PD, hi] <;> norm_num
    · simp [Problem.Charges.PD, hij]
  rw [h, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

/-- The lines of the marked span as coordinates among the six (`e_0` is the pair, `e_t` the line
`t`). -/
def lineCoords (S : Finset (Fin 5)) : Finset (Fin 6) := S.map (Fin.succEmb 5)

/-- The parity of the reversal at the four markings: `1, 1, 1, -1`. -/
theorem det_reversal_marked (h k : Fin 5) (hk : h ≠ k) (d : Fin 4) :
    (1 - (2 : ℂ) • Problem.Charges.PD (lineCoords (markedLines h k d))).det =
      (-1) ^ (markedLines h k d).card := by
  rw [det_reversal, lineCoords, Finset.card_map]

/-- For a unitary lift the extra phase is real on the pair only at `±1`, of determinant `+1` in six
dimensions. -/
theorem det_sign_six (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    (ε • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det = 1 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rcases hε with rfl | rfl <;> norm_num

end

end ClosedDescription.EndpointWeights
