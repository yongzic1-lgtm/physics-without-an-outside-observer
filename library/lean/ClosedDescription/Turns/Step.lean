import Mathlib
import Problem.Tables
import ClosedDescription.Unit.Uniqueness
import ClosedDescription.Unit.TwoDescriptions
import ClosedDescription.Unit.Paths

/-!
# The step is an operation of the pair

The pair of systems is a closed description (`PairState.description`): every recorded sequence of
operations of the two systems has a probability. This module constructs the step of the walk from that
description; no statement takes a symmetry or a unitarity of the step as a hypothesis.

* **The lines are alike.** The five lines renamed by a permutation are again a frame of the same pairing
  (`isFrame_comp`), and their product changes by the sign of the permutation (`omega_comp`). For an even
  renaming one unitary change of names carries every line to its image and keeps the pairing
  (`exists_unitary_even`); with every instrument renamed every record keeps its probability
  (`prob_rename`), the renaming is an exchange of the settings (`renameExchange`) and the description
  reproduces itself (`reproduces_rename`): `PairState.relabel_equivalent`. For an odd renaming no unitary
  carries every line to its image (`not_exists_unitary_odd`); one carries every line to its image with the
  two readings exchanged, and the renamed frame names the other quotient of the signed words
  (`PairState.relabel_odd`).
* **The observable that no renaming changes.** Among the shared observables `Γ(x) = ∑ x_t γ_t` on a set `M`
  of three or five lines (`x` a real unit vector vanishing outside `M`), those that no even renaming
  keeping `M` changes up to the names of their two readings (`UnchangedOn`) are exactly `x = ±1/√m` on `M`
  (`unchangedOn_iff`). For two lines this fails (`unchangedOn_two_lines`).
* **The step.** The line state of `t` is the pair after the first system has applied `γ_t`
  (`lineState_eq`); the line states are orthonormal (`trace_lines`). The step: both systems apply `Γ(x)`.
  For every real unit `x` it takes the line state of `t` to `∑_s (2 x_t x_s - δ_st)` times the line state
  of `s` (`step_eq_sum`), and its matrix of overlaps on the line states is `2 x xᵀ - 1` (`junction_apply`).
  For the unchanged `x` on `M` the junction is `(2/m) 𝐉 - 1 = 2P - 1` (`junction_eq`), hence unitary, of
  square one and commuting with the permutations of `M` (`junction_unitary`, `junction_mul_self`,
  `junction_commutesPerm`); the two signs of `x` are one operation of the pair (`step_same_operation`,
  `stepped_sign`).
* **The next line.** The probability that both systems read the line `s` alike after the step from the
  line `t`, given the record that prepared it (`nextLine`), is `(2 x_t x_s - δ_st)²` (`nextLine_eq`). For
  the unchanged `x`: `4/m²` for another line of `M`, `(1 - 2/m)²` for the same, zero outside `M`, one in
  sum, and `1/(m - 1)` for each other line given a change (`nextLine_ne`, `nextLine_self`, `nextLine_out`,
  `sum_nextLine`, `nextLine_given_change`); for five lines `4/25`, `9/25`, `1/4` (`nextLine_five`).

Thing: the pair of systems; a set of its lines that no record tells apart.
Unknown: which operation of the pair a step is; with which probability each line is the next.
Uses: `Assumptions` (`Description`, `Kind.Exchange`, `Description.settings`, `Description.segments`, `Description.Reproduces`, `Description.translate`); `Pairing` (`PairState`, `Instrument`, `PairState.after`, `after_append_first`, `after_append_second`, `operationOf`, `PairState.description`); `Uniqueness` (`PairState.isPairing_of_solution`, `Instrument.conj`, `PairState.after_translate`, `PairState.trace_conj_unitary`); `Observables` (`IsPairing`, `IsSharedObservable`, `trace_mul_of_rel`, `conj_sandwich`, `two_smul_one`); `TwoDescriptions` (`IsFrame`, `IsFrame.words` with `words_g`, `words_z`, `words_omega`, `words_nU`, `IsFrame.omega_eq`, `IsFrame.neg`, `IsFrame.omega_neg`, `IsFrame.exists_unitary`, `omega_five`, `neg_one_ne_one_mat`, `operationOf_append'`); `Paths` (`half_sq`, `trace_half`, `PathAmp.frame_transpose`, `translate_single`); `Problem.Words` (`omega`, `omega_map`, `gU`, `zU`, `nU`, `zp`, `zmod2_cases`); `Problem.Tables` (`ones`, `CommutesPerm`); Mathlib (matrices, permutations and their sign, finite sums, `Real.sqrt`).
Gives: `PairState.relabel_equivalent`, `PairState.relabel_odd`; `isFrame_comp`, `omega_comp`; `obs`, `UnchangedOn`, `unchangedOn_iff`, `unchangedOn_two_lines`; `lineState_eq`, `trace_lines`, `step_eq_sum`, `step_eq_unchanged`, `junction_apply`, `junction_eq`, `junction_unitary`, `junction_mul_self`, `junction_commutesPerm`, `stepped_sign`; `nextLine`, `nextLine_eq`, `nextLine_ne`, `nextLine_self`, `sum_nextLine`, `nextLine_given_change`, `nextLine_five`.
-/

namespace ClosedDescription

open Matrix Problem.Words

namespace Step

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-! ## 1. The lines are alike -/

/-- The five lines renamed by a permutation are again a frame of the same pairing. -/
theorem isFrame_comp (h : IsFrame J γ) (π : Equiv.Perm (Fin 5)) : IsFrame J (fun t => γ (π t)) where
  shared t := h.shared (π t)
  rel s t := by
    by_cases hst : s = t
    · subst hst
      have h1 := h.rel (π s) (π s)
      rw [if_pos rfl] at h1
      rw [if_pos rfl]
      exact h1
    · have h1 := h.rel (π s) (π t)
      rw [if_neg (fun e => hst (π.injective e))] at h1
      rw [if_neg hst]
      exact h1

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- A transposition of two letters reverses the product of the five letters: a finite fact on the
signed words, decided by the kernel. -/
theorem omega_swap_words : ∀ a b : Fin 5, a ≠ b →
    omega (fun t => gU (Equiv.swap a b t)) = zU * omega (gU : Fin 5 → U 5) := by
  decide +kernel

/-- A transposition of two lines reverses the product of the five lines of a frame. -/
theorem omega_swap (h : IsFrame J γ) {a b : Fin 5} (hab : a ≠ b) :
    omega (fun t => γ (Equiv.swap a b t)) = -omega γ := by
  calc omega (fun t => γ (Equiv.swap a b t))
      = omega (fun t => h.words (gU (Equiv.swap a b t))) := by simp only [h.words_g]
    _ = h.words (omega (fun t => gU (Equiv.swap a b t))) := omega_map h.words _
    _ = h.words (zU * omega gU) := by rw [omega_swap_words a b hab]
    _ = -omega γ := by rw [map_mul, h.words_z, h.words_omega, neg_one_mul]

/-- **The product of the renamed lines.** Renaming the five lines by a permutation multiplies their
product by the sign of the permutation. -/
theorem omega_comp (π : Equiv.Perm (Fin 5)) :
    ∀ γ' : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ, IsFrame J γ' →
      omega (fun t => γ' (π t)) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) • omega γ' := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    intro γ' _
    rw [map_one, Units.val_one, one_smul]
    rfl
  | swap_mul f a b hab ih =>
    intro γ' h
    have h1 : omega (fun t => γ' (Equiv.swap a b (f t))) =
        ((Equiv.Perm.sign f : ℤˣ) : ℤ) • omega (fun t => γ' (Equiv.swap a b t)) :=
      ih (fun t => γ' (Equiv.swap a b t)) (isFrame_comp h (Equiv.swap a b))
    show omega (fun t => γ' (Equiv.swap a b (f t))) = _
    rw [h1, omega_swap h hab, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.val_mul,
      Units.val_neg, Units.val_one, smul_neg, neg_one_mul, neg_smul]

/-- An even renaming keeps the product of the five lines. -/
theorem omega_comp_even (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)} (hπ : Equiv.Perm.sign π = 1) :
    omega (fun t => γ (π t)) = omega γ := by
  rw [omega_comp π γ h, hπ, Units.val_one, one_smul]

/-- An odd renaming reverses the product of the five lines. -/
theorem omega_comp_odd (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)} (hπ : Equiv.Perm.sign π = -1) :
    omega (fun t => γ (π t)) = -omega γ := by
  rw [omega_comp π γ h, hπ, Units.val_neg, Units.val_one, neg_smul, one_smul]

/-- **An even renaming is a change of names.** One unitary carries every line to its image and keeps
the pairing (in the form of `IsFrame.exists_unitary`). -/
theorem exists_unitary_even (hJ : IsPairing J) (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)}
    (hπ : Equiv.Perm.sign π = 1) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 4) ℂ, (∀ t, γ (π t) = V * γ t * Vᴴ) ∧ J = V * J * Vᵀ :=
  IsFrame.exists_unitary hJ hJ h (isFrame_comp h π) (omega_comp_even h hπ).symm

/-- An odd renaming is a change of names together with the exchange of the two readings of every line:
one unitary carries every line to the negative of its image and keeps the pairing. -/
theorem exists_unitary_odd (hJ : IsPairing J) (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)}
    (hπ : Equiv.Perm.sign π = -1) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 4) ℂ, (∀ t, -γ (π t) = V * γ t * Vᴴ) ∧ J = V * J * Vᵀ := by
  have hω : omega γ = omega (fun t => -γ (π t)) := by
    have e : omega (fun t => -γ (π t)) = -omega (fun t => γ (π t)) :=
      IsFrame.omega_neg (fun t => γ (π t))
    rw [e, omega_comp_odd h hπ, neg_neg]
  exact IsFrame.exists_unitary hJ hJ h (IsFrame.neg (isFrame_comp h π)) hω

/-- **No unitary carries every line to its image under an odd renaming**: it would carry the product of
the five lines, a multiple of one, to its negative. -/
theorem not_exists_unitary_odd (hJ : IsPairing J) (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)}
    (hπ : Equiv.Perm.sign π = -1) :
    ¬ ∃ V ∈ Matrix.unitaryGroup (Fin 4) ℂ, ∀ t, γ (π t) = V * γ t * Vᴴ := by
  rintro ⟨V, hV, hVγ⟩
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  have h1 : omega (fun t => γ (π t)) = V * omega γ * Vᴴ := by
    rw [omega_five, omega_five]
    simp only [hVγ]
    rw [conj_sandwich hVV, conj_sandwich hVV, conj_sandwich hVV, conj_sandwich hVV]
  rw [omega_comp_odd h hπ] at h1
  rcases h.omega_eq hJ with hω | hω
  · rw [hω, Matrix.mul_one, hVV'] at h1
    exact neg_one_ne_one_mat h1
  · rw [hω, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hVV', neg_neg] at h1
    exact neg_one_ne_one_mat h1.symm

/-- **An odd renaming exchanges the two quotients**: the renamed frame gives to the word `n e` the
matrix that the frame gives to `n (e + 1)`; so it names the other quotient of the signed words. -/
theorem words_comp_odd (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)} (hπ : Equiv.Perm.sign π = -1)
    (e : ZMod 2) : (isFrame_comp h π).words (nU e) = h.words (nU (e + 1)) := by
  rw [IsFrame.words_nU, IsFrame.words_nU, omega_comp_odd h hπ]
  rcases zmod2_cases e with rfl | rfl
  · rw [zero_add, zp_zero, zp_one, one_mul, neg_one_mul]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, zp_zero, zp_one, one_mul, neg_one_mul, neg_neg]

/-! ### The renaming of the description -/

theorem conjTranspose_mem_unitary {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) : Vᴴ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.1 hV

/-- The pairing kept by `V` is the pair kept by `V`. -/
theorem B_eq_of_two {B V : Matrix (Fin 4) (Fin 4) ℂ} (hJ : (2 : ℂ) • B = V * ((2 : ℂ) • B) * Vᵀ) :
    B = V * B * Vᵀ := by
  rw [Matrix.mul_smul, Matrix.smul_mul] at hJ
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) hJ

/-- The change of names `V` on the instruments (`K ↦ V K Vᴴ`), with its inverse (`Vᴴ`). -/
noncomputable def conjEquiv {V : Matrix (Fin 4) (Fin 4) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (O : Type) [Fintype O] : Instrument 4 O ≃ Instrument 4 O where
  toFun := Instrument.conj hV
  invFun := Instrument.conj (conjTranspose_mem_unitary hV)
  left_inv K := by
    have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
    apply Subtype.ext
    funext b
    show Vᴴ * (V * K.1 b * Vᴴ) * Vᴴᴴ = K.1 b
    rw [Matrix.conjTranspose_conjTranspose]
    calc Vᴴ * (V * K.1 b * Vᴴ) * V = (Vᴴ * V) * K.1 b * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = K.1 b := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
  right_inv K := by
    have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hV
    apply Subtype.ext
    funext b
    show V * (Vᴴ * K.1 b * Vᴴᴴ) * Vᴴ = K.1 b
    rw [Matrix.conjTranspose_conjTranspose]
    calc V * (Vᴴ * K.1 b * V) * Vᴴ = (V * Vᴴ) * K.1 b * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = K.1 b := by rw [hVV', Matrix.one_mul, Matrix.mul_one]

/-- The change of names `V` on the recorded operations: the instrument `K` becomes `V K Vᴴ`, the
participant and the reading are kept. -/
noncomputable def renameOp {V : Matrix (Fin 4) (Fin 4) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (O : Type) [Fintype O] :
    (Participant × Instrument 4 O × O) ≃ (Participant × Instrument 4 O × O) where
  toFun y := (y.1, conjEquiv hV O y.2.1, y.2.2)
  invFun y := (y.1, (conjEquiv hV O).symm y.2.1, y.2.2)
  left_inv y := by simp
  right_inv y := by simp

/-- A bijection of the elements, on the lists. -/
def listMapEquiv {α : Type*} (e : α ≃ α) : List α ≃ List α where
  toFun := List.map e
  invFun := List.map e.symm
  left_inv l := by simp [List.map_map, Function.comp_def]
  right_inv l := by simp [List.map_map, Function.comp_def]

/-- A record with every instrument renamed by the change of names `V`. -/
noncomputable def rename {V : Matrix (Fin 4) (Fin 4) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    {O : Type} [Fintype O] (l : List (Participant × Instrument 4 O × O)) :
    List (Participant × Instrument 4 O × O) :=
  l.map (renameOp hV O)

theorem rename_eq_translate {V : Matrix (Fin 4) (Fin 4) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    {O : Type} [Fintype O] (l : List (Participant × Instrument 4 O × O)) :
    rename hV l = Description.translate (fun y => [(Instrument.conj hV y.1, y.2)]) l := by
  rw [translate_single (Instrument.conj hV) l]
  rfl

/-- **The renaming keeps every probability.** With every instrument of either participant renamed by a
unitary `V` that keeps the pair, every recorded sequence keeps its probability. -/
theorem prob_rename (Ω : PairState 4) {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hB : Ω.B = V * Ω.B * Vᵀ) (O : Type) [Fintype O]
    (l : List (Participant × Instrument 4 O × O)) :
    (Ω.description O).prob (rename hV l) = (Ω.description O).prob l := by
  show (Ω.after (rename hV l) * (Ω.after (rename hV l))ᴴ).trace.re =
    (Ω.after l * (Ω.after l)ᴴ).trace.re
  rw [rename_eq_translate, PairState.after_translate Ω Ω hV hB,
    PairState.trace_conj_unitary (Matrix.mem_unitaryGroup_iff'.1 hV)]

/-- **The renaming is an exchange of the settings** (`Kind.Exchange`): the settings `(p, K) ↦ (p, V K Vᴴ)`,
the contexts of a setting renamed record by record, every result kept. -/
noncomputable def renameExchange (Ω : PairState 4) {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hB : Ω.B = V * Ω.B * Vᵀ) (O : Type) [Fintype O] :
    (Ω.description O).settings.Exchange where
  onThings := Equiv.prodCongr (Equiv.refl Participant) (conjEquiv hV O)
  onContexts := Equiv.prodCongr (listMapEquiv (renameOp hV O))
    (Equiv.prodCongr (Equiv.refl O) (listMapEquiv (renameOp hV O)))
  keeps c a := by
    obtain ⟨u, o, w⟩ := c
    obtain ⟨p, K⟩ := a
    show (Ω.description O).prob ((listMapEquiv (renameOp hV O)) u ++
        (p, conjEquiv hV O K, o) :: (listMapEquiv (renameOp hV O)) w) =
      (Ω.description O).prob (u ++ (p, K, o) :: w)
    have e : (listMapEquiv (renameOp hV O)) u ++ (p, conjEquiv hV O K, o) ::
        (listMapEquiv (renameOp hV O)) w = rename hV (u ++ (p, K, o) :: w) := by
      show u.map (renameOp hV O) ++ (p, conjEquiv hV O K, o) :: w.map (renameOp hV O) =
        (u ++ (p, K, o) :: w).map (renameOp hV O)
      rw [List.map_append, List.map_cons]
      rfl
    rw [e]
    exact prob_rename Ω hV hB O _

theorem renameExchange_onThings (Ω : PairState 4) {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hB : Ω.B = V * Ω.B * Vᵀ) (O : Type) [Fintype O]
    (a : Participant × Instrument 4 O) :
    (renameExchange Ω hV hB O).onThings a = (a.1, Instrument.conj hV a.2) :=
  rfl

/-- **The description reproduces itself under the renaming** (the translation `K ↦ V K Vᴴ`). -/
theorem reproduces_rename (Ω : PairState 4) {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hB : Ω.B = V * Ω.B * Vᵀ) (O : Type) [Fintype O] :
    (Ω.description O).Reproduces (Ω.description O) :=
  ⟨fun y => [(Instrument.conj hV y.1, y.2)], fun l => by
    rw [← rename_eq_translate, prob_rename Ω hV hB O]⟩

/-! ## 2. The observable that no renaming changes -/

/-- The shared observable with the real coefficients `x` on the five lines: `Γ(x) = ∑ t, x t • γ t`. -/
noncomputable def obs (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 5 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ t, (x t : ℂ) • γ t

/-- No renaming of the lines that maps the set `M` onto itself changes the observable `Γ(x)`, up to the
names of its two readings: for every even permutation `π` of the five lines with `π M = M`,
`Γ(x ∘ π) = Γ(x)` or `Γ(x ∘ π) = -Γ(x)`. -/
def UnchangedOn (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (M : Finset (Fin 5)) (x : Fin 5 → ℝ) : Prop :=
  ∀ π : Equiv.Perm (Fin 5), Equiv.Perm.sign π = 1 → (∀ t, π t ∈ M ↔ t ∈ M) →
    obs γ (fun t => x (π t)) = obs γ x ∨ obs γ (fun t => x (π t)) = -obs γ x

theorem obs_neg (x : Fin 5 → ℝ) : obs γ (fun t => -x t) = -obs γ x := by
  simp only [obs, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]

/-- The coefficients are read off the observable: `Tr(γ_s Γ(x)) = 4 x_s`. -/
theorem trace_mul_obs (h : IsFrame J γ) (x : Fin 5 → ℝ) (s : Fin 5) :
    (γ s * obs γ x).trace = 4 * (x s : ℂ) := by
  unfold obs
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_mul_of_rel h.rel, smul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem coeff_of_obs_eq (h : IsFrame J γ) {x y : Fin 5 → ℝ} (e : obs γ y = obs γ x) (s : Fin 5) :
    y s = x s := by
  have h1 := trace_mul_obs h y s
  rw [e, trace_mul_obs h x s] at h1
  have h2 : ((y s : ℝ) : ℂ) = ((x s : ℝ) : ℂ) := by linear_combination (-1 / 4 : ℂ) * h1
  exact_mod_cast h2

theorem coeff_of_obs_eq_neg (h : IsFrame J γ) {x y : Fin 5 → ℝ} (e : obs γ y = -obs γ x)
    (s : Fin 5) : y s = -x s := by
  have h1 := trace_mul_obs h y s
  rw [e, Matrix.mul_neg, Matrix.trace_neg, trace_mul_obs h x s] at h1
  have h2 : ((y s : ℝ) : ℂ) = ((-x s : ℝ) : ℂ) := by
    push_cast
    linear_combination (-1 / 4 : ℂ) * h1
  exact_mod_cast h2

theorem coeff_comp_eq (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)} {x : Fin 5 → ℝ}
    (e : obs γ (fun t => x (π t)) = obs γ x) (s : Fin 5) : x (π s) = x s :=
  coeff_of_obs_eq h e s

theorem coeff_comp_neg (h : IsFrame J γ) {π : Equiv.Perm (Fin 5)} {x : Fin 5 → ℝ}
    (e : obs γ (fun t => x (π t)) = -obs γ x) (s : Fin 5) : x (π s) = -x s :=
  coeff_of_obs_eq_neg h e s

/-- A cycle of three lines: an even permutation. -/
theorem exists_three_cycle {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = c ∧ σ b = a ∧ σ c = b ∧
      (∀ t, t ≠ a → t ≠ b → t ≠ c → σ t = t) ∧ Equiv.Perm.sign σ = 1 := by
  refine ⟨Equiv.swap a b * Equiv.swap a c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  · intro t hta htb htc
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hta htc,
      Equiv.swap_apply_of_ne_of_ne hta htb]
  · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hac]
    simp

/-- If no renaming keeping `M` changes `Γ(x)` and `x` is a unit vector, `x` takes one value on any three
lines of `M`: a cycle of the three lines keeps `x` (the other alternative forces `x = 0`). -/
theorem eq_of_three (h : IsFrame J γ) {M : Finset (Fin 5)} {x : Fin 5 → ℝ} (hU : UnchangedOn γ M x)
    (hx1 : ∑ t, x t ^ 2 = 1) {a b c : Fin 5} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : x a = x b ∧ x a = x c := by
  obtain ⟨σ, hσa, hσb, hσc, hσt, hsign⟩ := exists_three_cycle hab hac hbc
  have hM : ∀ t, σ t ∈ M ↔ t ∈ M := by
    intro t
    by_cases hta : t = a
    · rw [hta, hσa]
      exact ⟨fun _ => ha, fun _ => hc⟩
    by_cases htb : t = b
    · rw [htb, hσb]
      exact ⟨fun _ => hb, fun _ => ha⟩
    by_cases htc : t = c
    · rw [htc, hσc]
      exact ⟨fun _ => hc, fun _ => hb⟩
    rw [hσt t hta htb htc]
  rcases hU σ hsign hM with e | e
  · have e1 := coeff_comp_eq h e a
    have e2 := coeff_comp_eq h e c
    have e3 := coeff_comp_eq h e b
    rw [hσa] at e1
    rw [hσc] at e2
    rw [hσb] at e3
    exact ⟨e3, e1.symm⟩
  · exfalso
    have e1 := coeff_comp_neg h e a
    have e2 := coeff_comp_neg h e c
    have e3 := coeff_comp_neg h e b
    rw [hσa] at e1
    rw [hσc] at e2
    rw [hσb] at e3
    have hxa : x a = 0 := by linarith
    have hxb : x b = 0 := by linarith
    have hxc : x c = 0 := by linarith
    have hzero : ∀ t, x t = 0 := by
      intro t
      by_cases hta : t = a
      · rw [hta, hxa]
      by_cases htb : t = b
      · rw [htb, hxb]
      by_cases htc : t = c
      · rw [htc, hxc]
      have e4 := coeff_comp_neg h e t
      rw [hσt t hta htb htc] at e4
      linarith
    have hsum : ∑ t, x t ^ 2 = 0 := by simp [hzero]
    linarith

/-- **The observable that no renaming changes.** For a set `M` of three or five lines and a real unit
vector `x` vanishing outside `M`, no even renaming keeping `M` changes `Γ(x)` (up to the names of its two
readings) exactly when `x` is `1/√m` on all of `M` or `-1/√m` on all of `M`. For two lines the statement
fails: `(1, -1)/√2` on `M = {0, 1}` is unchanged as well (`unchangedOn_two_lines`,
`not_unchangedOn_iff_two_lines`). -/
theorem unchangedOn_iff (h : IsFrame J γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) :
    UnchangedOn γ M x ↔
      ∃ c : ℝ, (c = 1 / Real.sqrt M.card ∨ c = -(1 / Real.sqrt M.card)) ∧ ∀ t ∈ M, x t = c := by
  have hm : (0 : ℝ) < M.card := by
    rcases hM with h3 | h5
    · rw [h3]; norm_num
    · rw [h5]; norm_num
  constructor
  · intro hU
    obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ t ∈ M, x t = k := by
      rcases hM with h3 | h5
      · obtain ⟨a, b, c, hab, hac, hbc, hMabc⟩ := Finset.card_eq_three.1 h3
        have ha : a ∈ M := by rw [hMabc]; simp
        have hb : b ∈ M := by rw [hMabc]; simp
        have hc : c ∈ M := by rw [hMabc]; simp
        obtain ⟨e1, e2⟩ := eq_of_three h hU hx1 ha hb hc hab hac hbc
        refine ⟨x a, fun t ht => ?_⟩
        rw [hMabc] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · rfl
        · exact e1.symm
        · exact e2.symm
      · have hMu : M = Finset.univ := Finset.eq_univ_of_card M (by rw [h5, Fintype.card_fin])
        have hmem : ∀ t : Fin 5, t ∈ M := fun t => by rw [hMu]; exact Finset.mem_univ t
        obtain ⟨e1, e2⟩ :=
          eq_of_three h hU hx1 (hmem 0) (hmem 1) (hmem 2) (by decide) (by decide) (by decide)
        obtain ⟨e3, e4⟩ :=
          eq_of_three h hU hx1 (hmem 2) (hmem 3) (hmem 4) (by decide) (by decide) (by decide)
        have hall : ∀ t : Fin 5, x t = x 0 := by
          intro t
          fin_cases t
          · rfl
          · exact e1.symm
          · exact e2.symm
          · exact e3.symm.trans e2.symm
          · exact e4.symm.trans e2.symm
        exact ⟨x 0, fun t _ => hall t⟩
    have hsum : (M.card : ℝ) * k ^ 2 = 1 := by
      have e1 : ∑ t, x t ^ 2 = ∑ t ∈ M, x t ^ 2 :=
        (Finset.sum_subset (Finset.subset_univ M) (fun t _ ht => by rw [hx0 t ht]; ring)).symm
      have e2 : ∑ t ∈ M, x t ^ 2 = ∑ t ∈ M, k ^ 2 :=
        Finset.sum_congr rfl (fun t ht => by rw [hk t ht])
      rw [← hx1, e1, e2, Finset.sum_const, nsmul_eq_mul]
    have hk2 : k ^ 2 = (1 / Real.sqrt M.card) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hm.le, one_pow, eq_div_iff hm.ne', mul_comm]
      exact hsum
    exact ⟨k, sq_eq_sq_iff_eq_or_eq_neg.1 hk2, hk⟩
  · rintro ⟨c, -, hc⟩ π _ hπM
    left
    congr 1
    funext t
    by_cases ht : t ∈ M
    · rw [hc t ht, hc (π t) ((hπM t).2 ht)]
    · rw [hx0 t ht, hx0 (π t) (fun h' => ht ((hπM t).1 h'))]

/-- For the unchanged `x` on `M`, `x_t x_s = 1/m` on `M`. -/
theorem mul_coeff_eq (h : IsFrame J γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x)
    {s t : Fin 5} (hs : s ∈ M) (ht : t ∈ M) : x t * x s = 1 / M.card := by
  have hm : (0 : ℝ) < M.card := by
    rcases hM with h3 | h5
    · rw [h3]; norm_num
    · rw [h5]; norm_num
  obtain ⟨c, hc, hxc⟩ := (unchangedOn_iff h hM hx0 hx1).1 hU
  rw [hxc t ht, hxc s hs]
  rcases hc with rfl | rfl
  · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hm.le]
  · rw [neg_mul_neg, div_mul_div_comm, one_mul, Real.mul_self_sqrt hm.le]

/-- The hypotheses are not empty: for three or five lines an unchanged unit vector exists. -/
theorem exists_unchanged {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5) :
    ∃ x : Fin 5 → ℝ, (∀ t, t ∉ M → x t = 0) ∧ ∑ t, x t ^ 2 = 1 ∧ UnchangedOn γ M x := by
  have hm : (0 : ℝ) < M.card := by
    rcases hM with h3 | h5
    · rw [h3]; norm_num
    · rw [h5]; norm_num
  refine ⟨fun t => if t ∈ M then 1 / Real.sqrt M.card else 0, fun t ht => if_neg ht, ?_, ?_⟩
  · have e1 : ∑ t, (if t ∈ M then 1 / Real.sqrt M.card else 0) ^ 2 =
        ∑ t ∈ M, (if t ∈ M then 1 / Real.sqrt M.card else 0) ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ M) (fun t _ ht => by rw [if_neg ht]; ring)).symm
    have e2 : ∑ t ∈ M, (if t ∈ M then 1 / Real.sqrt M.card else 0) ^ 2 =
        ∑ t ∈ M, (1 / Real.sqrt M.card) ^ 2 :=
      Finset.sum_congr rfl (fun t ht => by rw [if_pos ht])
    show ∑ t, (if t ∈ M then 1 / Real.sqrt M.card else 0) ^ 2 = 1
    rw [e1, e2, Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt hm.le, one_pow,
      mul_one_div_cancel hm.ne']
  · intro π _ hπM
    left
    congr 1
    funext t
    show (if π t ∈ M then 1 / Real.sqrt M.card else 0) = (if t ∈ M then 1 / Real.sqrt M.card else 0)
    by_cases ht : t ∈ M
    · rw [if_pos ht, if_pos ((hπM t).2 ht)]
    · rw [if_neg ht, if_neg (fun h' => ht ((hπM t).1 h'))]

/-- **For two lines the statement fails.** On `M = {0, 1}` the unit vector `(1, -1, 0, 0, 0)/√2`
vanishes outside `M` and no even renaming keeping `M` changes `Γ(x)` up to the names of its two readings
(those that exchange `0` and `1` reverse it), but it is not constant on `M`. -/
theorem unchangedOn_two_lines :
    ∃ x : Fin 5 → ℝ, (∀ t, t ∉ ({0, 1} : Finset (Fin 5)) → x t = 0) ∧ ∑ t, x t ^ 2 = 1 ∧
      UnchangedOn γ {0, 1} x ∧ x 0 ≠ x 1 := by
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 1 / 2 :=
    ⟨1 / Real.sqrt 2, by positivity,
      by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]⟩
  let x : Fin 5 → ℝ := fun t => if t = 0 then r else if t = 1 then -r else 0
  have hx0 : x 0 = r := by
    show (if (0 : Fin 5) = 0 then r else if (0 : Fin 5) = 1 then -r else 0) = r
    exact if_pos rfl
  have hx1 : x 1 = -r := by
    show (if (1 : Fin 5) = 0 then r else if (1 : Fin 5) = 1 then -r else 0) = -r
    rw [if_neg (by decide), if_pos rfl]
  have hout : ∀ u : Fin 5, u ≠ 0 → u ≠ 1 → x u = 0 := by
    intro u h0 h1
    show (if u = 0 then r else if u = 1 then -r else 0) = 0
    rw [if_neg h0, if_neg h1]
  have hmem : ∀ u : Fin 5, u ∈ ({0, 1} : Finset (Fin 5)) ↔ (u = 0 ∨ u = 1) := fun u => by simp
  refine ⟨x, fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [hmem] at ht
    push_neg at ht
    exact hout t ht.1 ht.2
  · rw [Fin.sum_univ_five, hx0, hx1, hout 2 (by decide) (by decide), hout 3 (by decide) (by decide),
      hout 4 (by decide) (by decide)]
    nlinarith [hr2]
  · intro π _ hπM
    have hπ0 : π 0 = 0 ∨ π 0 = 1 := (hmem _).1 ((hπM 0).2 ((hmem 0).2 (Or.inl rfl)))
    have hπ1 : π 1 = 0 ∨ π 1 = 1 := (hmem _).1 ((hπM 1).2 ((hmem 1).2 (Or.inr rfl)))
    have hne : π 0 ≠ π 1 := fun e => absurd (π.injective e) (by decide)
    have hothers : ∀ t : Fin 5, t ≠ 0 → t ≠ 1 → π t ≠ 0 ∧ π t ≠ 1 := by
      intro t h0 h1
      have hnot : ¬(π t = 0 ∨ π t = 1) := by
        intro hp
        rcases (hmem t).1 ((hπM t).1 ((hmem (π t)).2 hp)) with e | e
        · exact h0 e
        · exact h1 e
      push_neg at hnot
      exact hnot
    rcases hπ0 with h0 | h0
    · have h1 : π 1 = 1 := by
        rcases hπ1 with e | e
        · exact absurd (h0.trans e.symm) hne
        · exact e
      left
      congr 1
      funext t
      show x (π t) = x t
      by_cases ht0 : t = 0
      · rw [ht0, h0]
      by_cases ht1 : t = 1
      · rw [ht1, h1]
      obtain ⟨hp0, hp1⟩ := hothers t ht0 ht1
      rw [hout t ht0 ht1, hout (π t) hp0 hp1]
    · have h1 : π 1 = 0 := by
        rcases hπ1 with e | e
        · exact e
        · exact absurd (h0.trans e.symm) hne
      right
      rw [← obs_neg]
      congr 1
      funext t
      show x (π t) = -x t
      by_cases ht0 : t = 0
      · rw [ht0, h0, hx0, hx1]
      by_cases ht1 : t = 1
      · rw [ht1, h1, hx0, hx1, neg_neg]
      obtain ⟨hp0, hp1⟩ := hothers t ht0 ht1
      rw [hout t ht0 ht1, hout (π t) hp0 hp1, neg_zero]
  · rw [hx0, hx1]
    intro e
    linarith

/-- So the statement of `unchangedOn_iff` is false for `m = 2`. -/
theorem not_unchangedOn_iff_two_lines :
    ¬ ∀ x : Fin 5 → ℝ, (∀ t, t ∉ ({0, 1} : Finset (Fin 5)) → x t = 0) → ∑ t, x t ^ 2 = 1 →
      (UnchangedOn γ {0, 1} x ↔
        ∃ c : ℝ, (c = 1 / Real.sqrt (({0, 1} : Finset (Fin 5)).card : ℝ) ∨
          c = -(1 / Real.sqrt (({0, 1} : Finset (Fin 5)).card : ℝ))) ∧
          ∀ t ∈ ({0, 1} : Finset (Fin 5)), x t = c) := by
  intro hall
  obtain ⟨x, hx0, hx1, hU, hne⟩ := unchangedOn_two_lines (γ := γ)
  obtain ⟨c, -, hc⟩ := (hall x hx0 hx1).1 hU
  exact hne ((hc 0 (by simp)).trans (hc 1 (by simp)).symm)

/-! ## 3. The observable as an operation; the line states -/

theorem obs_herm (h : IsFrame J γ) (x : Fin 5 → ℝ) : (obs γ x)ᴴ = obs γ x := by
  unfold obs
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.conjTranspose_smul, (h.shared t).1, ← starRingEnd_apply, Complex.conj_ofReal]

/-- `γ_t Γ(x) + Γ(x) γ_t = 2 x_t`. -/
theorem anticomm_obs (h : IsFrame J γ) (x : Fin 5 → ℝ) (t : Fin 5) :
    γ t * obs γ x + obs γ x * γ t = (2 * (x t : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold obs
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have e : ∀ s, γ t * ((x s : ℂ) • γ s) + (x s : ℂ) • γ s * γ t =
      (x s : ℂ) • (if t = s then (2 : Matrix (Fin 4) (Fin 4) ℂ) else 0) := by
    intro s
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h.rel t s]
  rw [Finset.sum_congr rfl (fun s _ => e s)]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← two_smul_one, smul_smul, mul_comm]

/-- `Γ(x)² = ∑ x_t²`. -/
theorem obs_mul_self (h : IsFrame J γ) (x : Fin 5 → ℝ) :
    obs γ x * obs γ x = ((∑ t, x t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hL : ∑ t, (x t : ℂ) • (γ t * obs γ x) = obs γ x * obs γ x := by
    calc ∑ t, (x t : ℂ) • (γ t * obs γ x) = ∑ t, ((x t : ℂ) • γ t) * obs γ x :=
          Finset.sum_congr rfl fun t _ => (smul_mul_assoc _ _ _).symm
      _ = (∑ t, (x t : ℂ) • γ t) * obs γ x := by rw [Finset.sum_mul]
      _ = obs γ x * obs γ x := rfl
  have hR : ∑ t, (x t : ℂ) • (obs γ x * γ t) = obs γ x * obs γ x := by
    calc ∑ t, (x t : ℂ) • (obs γ x * γ t) = ∑ t, obs γ x * ((x t : ℂ) • γ t) :=
          Finset.sum_congr rfl fun t _ => (mul_smul_comm _ _ _).symm
      _ = obs γ x * (∑ t, (x t : ℂ) • γ t) := by rw [Finset.mul_sum]
      _ = obs γ x * obs γ x := rfl
  have e1 : ∀ t, (x t : ℂ) • (γ t * obs γ x + obs γ x * γ t) =
      ((2 * x t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro t
    rw [anticomm_obs h x t, smul_smul]
    congr 1
    push_cast
    ring
  have e2 : (2 : ℂ) • (obs γ x * obs γ x) =
      ∑ t, (x t : ℂ) • (γ t * obs γ x + obs γ x * γ t) := by
    simp only [smul_add, Finset.sum_add_distrib, hL, hR, two_smul]
  have e3 : ∑ t, (x t : ℂ) • (γ t * obs γ x + obs γ x * γ t) =
      (2 * ((∑ t, x t ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Finset.sum_congr rfl (fun t _ => e1 t), ← Finset.sum_smul]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  calc obs γ x * obs γ x = (1 / 2 : ℂ) • ((2 : ℂ) • (obs γ x * obs γ x)) := by
        rw [smul_smul]; norm_num
    _ = (1 / 2 : ℂ) • ((2 * ((∑ t, x t ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
        rw [e2, e3]
    _ = ((∑ t, x t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [smul_smul]
        congr 1
        ring

theorem obs_sq_one (h : IsFrame J γ) {x : Fin 5 → ℝ} (hx : ∑ t, x t ^ 2 = 1) :
    obs γ x * obs γ x = 1 := by
  rw [obs_mul_self h x, hx, Complex.ofReal_one, one_smul]

/-- For a real unit `x` the observable `Γ(x)` is unitary: an operation of one system. -/
theorem obs_unitary (h : IsFrame J γ) {x : Fin 5 → ℝ} (hx : ∑ t, x t ^ 2 = 1) :
    (obs γ x)ᴴ * obs γ x = 1 := by
  rw [obs_herm h x, obs_sq_one h hx]

theorem line_unitary (h : IsFrame J γ) (t : Fin 5) : (γ t)ᴴ * γ t = 1 := by
  rw [(h.shared t).1]
  exact h.rel_words.sq t

/-- A shared observable passes from one system to the other: `B γ_tᵀ = γ_t B`. -/
theorem B_mul_transpose (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) (t : Fin 5) :
    Ω.B * (γ t)ᵀ = γ t * Ω.B := by
  have h1 := PathAmp.frame_transpose h t
  rw [Matrix.smul_mul, Matrix.mul_smul] at h1
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h1

theorem B_mul_obs_transpose (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) (x : Fin 5 → ℝ) :
    Ω.B * (obs γ x)ᵀ = obs γ x * Ω.B := by
  unfold obs
  rw [Matrix.transpose_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, B_mul_transpose Ω h t]

/-- An instrument of one system with one reading that occurs: the reading `true` has the matrix `V`
(unitary), the reading `false` the matrix `0`. Applied, it is the operation `V`. -/
noncomputable def oneReading (V : Matrix (Fin 4) (Fin 4) ℂ) (hV : Vᴴ * V = 1) : Instrument 4 Bool :=
  ⟨fun b => bif b then V else 0, by
    rw [Fintype.sum_bool]
    show Vᴴ * V + (0 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * 0 = 1
    rw [hV, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero]⟩

/-- The record in which the first system applies the line `t`. -/
noncomputable def lineRecord (h : IsFrame J γ) (t : Fin 5) :
    List (Participant × Instrument 4 Bool × Bool) :=
  [(Participant.first, oneReading (γ t) (line_unitary h t), true)]

/-- The line state of `t`: the pair after the first system has applied the line `t`. -/
noncomputable def lineState (Ω : PairState 4) (h : IsFrame J γ) (t : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Ω.after (lineRecord h t)

theorem after_lineRecord (Ω : PairState 4) (h : IsFrame J γ) (t : Fin 5) :
    Ω.after (lineRecord h t) = γ t * Ω.B := by
  have e := Ω.after_append_first [] (oneReading (γ t) (line_unitary h t)) true
  rw [List.nil_append] at e
  rw [lineRecord, e]
  have e0 : Ω.after ([] : List (Participant × Instrument 4 Bool × Bool)) = Ω.B := by
    simp [PairState.after, operationOf_nil]
  rw [e0]
  rfl

/-- **The line state** is `γ_t B`. -/
theorem lineState_eq (Ω : PairState 4) (h : IsFrame J γ) (t : Fin 5) :
    lineState Ω h t = γ t * Ω.B :=
  after_lineRecord Ω h t

/-- The overlap `⟨Y, X⟩ = Tr(Yᴴ X)` of two states of the pair, given by their matrices of coefficients. -/
noncomputable def overlap (Y X : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (Yᴴ * X).trace

theorem overlap_lines (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) (a : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    overlap (γ a * Ω.B) (X * Ω.B) = (γ a * X).trace / 4 := by
  unfold overlap
  rw [Matrix.conjTranspose_mul, (h.shared a).1]
  calc (Ω.Bᴴ * γ a * (X * Ω.B)).trace = (Ω.Bᴴ * (γ a * (X * Ω.B))).trace := by
        rw [Matrix.mul_assoc]
    _ = (γ a * (X * Ω.B) * Ω.Bᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (γ a * X * (Ω.B * Ω.Bᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (γ a * X).trace / 4 := by
        rw [half_sq hJ, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
        ring

/-- **The line states are orthonormal**: `Tr[(γ_s B)(γ_t B)ᴴ] = δ_st`. -/
theorem trace_lines (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) (s t : Fin 5) :
    ((γ s * Ω.B) * (γ t * Ω.B)ᴴ).trace = if s = t then 1 else 0 := by
  rw [Matrix.conjTranspose_mul, (h.shared t).1]
  calc (γ s * Ω.B * (Ω.Bᴴ * γ t)).trace = (γ s * (Ω.B * Ω.Bᴴ) * γ t).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((1 / 4 : ℂ) • (γ s * γ t)).trace := by
        rw [half_sq hJ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = if s = t then 1 else 0 := by
        rw [Matrix.trace_smul, trace_mul_of_rel h.rel s t, smul_eq_mul]
        split_ifs <;> norm_num

theorem overlap_lineState (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) (s t : Fin 5) :
    overlap (lineState Ω h s) (lineState Ω h t) = if s = t then 1 else 0 := by
  rw [lineState_eq, lineState_eq, overlap_lines Ω hJ h, trace_mul_of_rel h.rel s t]
  split_ifs <;> norm_num

/-- The shared test of the line `s` on the line states: `(γ_s ⊗ γ_s) e_r = ± e_r`, `+` on its own line
state, `-` on the others. -/
theorem line_test_on_lines (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) (s r : Fin 5) :
    γ s * (γ r * Ω.B) * (γ s)ᵀ = (if s = r then (1 : ℂ) else -1) • (γ r * Ω.B) := by
  calc γ s * (γ r * Ω.B) * (γ s)ᵀ = γ s * γ r * (Ω.B * (γ s)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = γ s * γ r * γ s * Ω.B := by
        rw [B_mul_transpose Ω h s]
        simp only [Matrix.mul_assoc]
    _ = (if s = r then (1 : ℂ) else -1) • (γ r * Ω.B) := by
        split_ifs with hsr
        · rw [← hsr, h.rel_words.sq s, Matrix.one_mul, one_smul]
        · have hanti : γ s * γ r = -(γ r * γ s) := by
            have h1 := h.rel s r
            rw [if_neg hsr] at h1
            exact eq_neg_of_add_eq_zero_left h1
          rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, h.rel_words.sq s, Matrix.mul_one,
            Matrix.neg_mul, neg_one_smul]

/-! ## The test of a line -/

/-- The sign of a reading: `1` for `true`, `-1` for `false`. -/
def readSign (b : Bool) : ℝ :=
  bif b then 1 else -1

theorem readSign_true : readSign true = 1 :=
  rfl

theorem readSign_false : readSign false = -1 :=
  rfl

theorem readSign_mul_self (b : Bool) : readSign b * readSign b = 1 := by
  cases b <;> norm_num [readSign]

theorem readSign_not (b : Bool) : readSign (!b) = -readSign b := by
  cases b <;> norm_num [readSign]

/-- The matrix of the reading `b` of the test of the line `s`: `(1 + σ γ_s)/2`, `σ` the sign of `b`. -/
noncomputable def testMat (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (s : Fin 5) (b : Bool) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + (readSign b : ℂ) • γ s)

theorem readSign_sq_complex (b : Bool) : (readSign b : ℂ) * (readSign b : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, readSign_mul_self, Complex.ofReal_one]

theorem testMat_herm (h : IsFrame J γ) (s : Fin 5) (b : Bool) : (testMat γ s b)ᴴ = testMat γ s b := by
  have hs := (h.shared s).1
  cases b <;> simp [testMat, readSign, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hs]

theorem testMat_mul_self (h : IsFrame J γ) (s : Fin 5) (b : Bool) :
    testMat γ s b * testMat γ s b = testMat γ s b := by
  have hss : γ s * γ s = 1 := h.rel_words.sq s
  have hσ := readSign_sq_complex b
  have e : (1 + (readSign b : ℂ) • γ s) * (1 + (readSign b : ℂ) • γ s) =
      (2 : ℂ) • (1 + (readSign b : ℂ) • γ s) := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hss, hσ, one_smul, two_smul]
    abel
  unfold testMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul]
  norm_num

theorem testMat_add (s : Fin 5) : testMat γ s true + testMat γ s false = 1 := by
  simp only [testMat, readSign_true, readSign_false, Complex.ofReal_one, Complex.ofReal_neg, one_smul,
    neg_smul, ← smul_add]
  have e : (1 : Matrix (Fin 4) (Fin 4) ℂ) + γ s + (1 + -γ s) = (2 : ℂ) • 1 := by
    rw [two_smul]
    abel
  rw [e, smul_smul]
  norm_num

theorem trace_testMat (h : IsFrame J γ) (s : Fin 5) (b : Bool) : (testMat γ s b).trace = 2 := by
  unfold testMat
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, (h.shared s).2.1, Matrix.trace_one,
    Fintype.card_fin, smul_zero, add_zero, smul_eq_mul]
  norm_num

/-- `P_σ γ_s = σ P_σ`. -/
theorem testMat_mul_line_self (h : IsFrame J γ) (s : Fin 5) (b : Bool) :
    testMat γ s b * γ s = (readSign b : ℂ) • testMat γ s b := by
  have hss : γ s * γ s = 1 := h.rel_words.sq s
  have hσ := readSign_sq_complex b
  have eL : testMat γ s b * γ s = (1 / 2 : ℂ) • (γ s + (readSign b : ℂ) • 1) := by
    unfold testMat
    rw [Matrix.smul_mul, add_mul, Matrix.one_mul, Matrix.smul_mul, hss]
  have eR : (readSign b : ℂ) • testMat γ s b = (1 / 2 : ℂ) • ((readSign b : ℂ) • 1 + γ s) := by
    unfold testMat
    rw [smul_comm, smul_add, smul_smul, hσ, one_smul]
  rw [eL, eR, add_comm]

/-- For another line `r`: `P_σ γ_r = γ_r P_{-σ}`. -/
theorem testMat_mul_line_other (h : IsFrame J γ) {s r : Fin 5} (hrs : r ≠ s) (b : Bool) :
    testMat γ s b * γ r = γ r * testMat γ s (!b) := by
  have hanti : γ s * γ r = -(γ r * γ s) := by
    have h1 := h.rel s r
    rw [if_neg (Ne.symm hrs)] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hneg : (readSign (!b) : ℂ) = -(readSign b : ℂ) := by rw [readSign_not, Complex.ofReal_neg]
  unfold testMat
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, hanti, hneg, Matrix.mul_smul, smul_neg, neg_smul]

/-- `P_{-σ} P_σ = 0`. -/
theorem testMat_not_mul (h : IsFrame J γ) (s : Fin 5) (b : Bool) :
    testMat γ s (!b) * testMat γ s b = 0 := by
  have hss : γ s * γ s = 1 := h.rel_words.sq s
  have hσ := readSign_sq_complex b
  have hneg : (readSign (!b) : ℂ) = -(readSign b : ℂ) := by rw [readSign_not, Complex.ofReal_neg]
  have e : (1 + (-(readSign b : ℂ)) • γ s) * (1 + (readSign b : ℂ) • γ s) = 0 := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hss, neg_mul, hσ, neg_smul, one_smul]
    abel
  unfold testMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hneg, e, smul_zero]

/-- **The test of a line on a line**: `P_σ γ_r P_σ = σ δ_rs P_σ`. -/
theorem testMat_line (h : IsFrame J γ) (s r : Fin 5) (b : Bool) :
    testMat γ s b * γ r * testMat γ s b =
      if r = s then (readSign b : ℂ) • testMat γ s b else 0 := by
  split_ifs with hrs
  · rw [hrs, testMat_mul_line_self h s b, Matrix.smul_mul, testMat_mul_self h s b]
  · rw [testMat_mul_line_other h hrs b, Matrix.mul_assoc, testMat_not_mul h s b, Matrix.mul_zero]

theorem testMat_mul_obs_mul (h : IsFrame J γ) (s : Fin 5) (b : Bool) (x : Fin 5 → ℝ) :
    testMat γ s b * obs γ x * testMat γ s b = ((x s : ℂ) * (readSign b : ℂ)) • testMat γ s b := by
  unfold obs
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, testMat_line h s, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]

theorem B_mul_testMat (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) (s : Fin 5) (b : Bool) :
    Ω.B * (testMat γ s b)ᵀ = testMat γ s b * Ω.B := by
  unfold testMat
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, B_mul_transpose Ω h s,
    Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

/-- The test of the line `s`: the instrument with the two readings of `γ_s`, the matrices
`(1 + γ_s)/2` (reading `true`) and `(1 - γ_s)/2` (reading `false`). -/
noncomputable def lineTest (h : IsFrame J γ) (s : Fin 5) : Instrument 4 Bool :=
  ⟨testMat γ s, by
    rw [Fintype.sum_bool, testMat_herm h s true, testMat_herm h s false, testMat_mul_self h s true,
      testMat_mul_self h s false, testMat_add]⟩

theorem conj_testMat (V : Matrix (Fin 4) (Fin 4) ℂ) (t : Fin 5) (b : Bool) :
    V * testMat γ t b * Vᴴ = (1 / 2 : ℂ) • (V * Vᴴ + (readSign b : ℂ) • (V * γ t * Vᴴ)) := by
  simp only [testMat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- An even renaming carries the test of the line `t` to the test of the line `π t`, readings kept. -/
theorem conj_lineTest (h : IsFrame J γ) {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) {π : Equiv.Perm (Fin 5)}
    (hVγ : ∀ t, γ (π t) = V * γ t * Vᴴ) (t : Fin 5) :
    Instrument.conj hV (lineTest h t) = lineTest h (π t) := by
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  apply Subtype.ext
  funext b
  show V * testMat γ t b * Vᴴ = testMat γ (π t) b
  rw [conj_testMat, hVV', ← hVγ, testMat]

/-- An odd renaming (with every line reversed) carries the test of the line `t` to the test of the line
`π t` with the two readings exchanged. -/
theorem conj_lineTest_odd (h : IsFrame J γ) {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) {π : Equiv.Perm (Fin 5)}
    (hVγ : ∀ t, -γ (π t) = V * γ t * Vᴴ) (t : Fin 5) (b : Bool) :
    (Instrument.conj hV (lineTest h t)).1 b = (lineTest h (π t)).1 (!b) := by
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  show V * testMat γ t b * Vᴴ = testMat γ (π t) (!b)
  rw [conj_testMat, hVV', ← hVγ, testMat, readSign_not, Complex.ofReal_neg, smul_neg, neg_smul]

/-! ## 3. The step -/

/-- The record of the step: both systems apply the observable `Γ(x)`. -/
noncomputable def stepRecord (h : IsFrame J γ) (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1) :
    List (Participant × Instrument 4 Bool × Bool) :=
  [(Participant.first, oneReading (obs γ x) (obs_unitary h hx), true),
    (Participant.second, oneReading (obs γ x) (obs_unitary h hx), true)]

theorem after_step (Ω : PairState 4) (h : IsFrame J γ) (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1)
    (l : List (Participant × Instrument 4 Bool × Bool)) :
    Ω.after (l ++ stepRecord h x hx) = obs γ x * Ω.after l * (obs γ x)ᵀ := by
  have e : l ++ stepRecord h x hx =
      (l ++ [(Participant.first, oneReading (obs γ x) (obs_unitary h hx), true)]) ++
        [(Participant.second, oneReading (obs γ x) (obs_unitary h hx), true)] := by
    simp [stepRecord]
  rw [e, Ω.after_append_second, Ω.after_append_first]
  rfl

/-- The record that prepares the line state of `t` and makes the step with `Γ(x)`. -/
noncomputable def prepRecord (h : IsFrame J γ) (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1) (t : Fin 5) :
    List (Participant × Instrument 4 Bool × Bool) :=
  lineRecord h t ++ stepRecord h x hx

/-- The pair after the step from the line state of `t`. -/
noncomputable def stepped (Ω : PairState 4) (h : IsFrame J γ) (x : Fin 5 → ℝ)
    (hx : ∑ t, x t ^ 2 = 1) (t : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  Ω.after (prepRecord h x hx t)

theorem stepped_eq (Ω : PairState 4) (h : IsFrame J γ) (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1)
    (t : Fin 5) : stepped Ω h x hx t = obs γ x * (γ t * Ω.B) * (obs γ x)ᵀ := by
  rw [stepped, prepRecord, after_step, after_lineRecord]

/-- The step on a line state: `Γ γ_t B Γᵀ = (2 x_t Γ - γ_t) B`. -/
theorem step_eq (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {x : Fin 5 → ℝ}
    (hx : ∑ t, x t ^ 2 = 1) (t : Fin 5) :
    obs γ x * (γ t * Ω.B) * (obs γ x)ᵀ = ((2 * (x t : ℂ)) • obs γ x - γ t) * Ω.B := by
  have hΓγ : obs γ x * γ t = (2 * (x t : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - γ t * obs γ x := by
    rw [← anticomm_obs h x t]
    abel
  calc obs γ x * (γ t * Ω.B) * (obs γ x)ᵀ = obs γ x * γ t * (Ω.B * (obs γ x)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = obs γ x * γ t * obs γ x * Ω.B := by
        rw [B_mul_obs_transpose Ω h x]
        simp only [Matrix.mul_assoc]
    _ = ((2 * (x t : ℂ)) • obs γ x - γ t) * Ω.B := by
        rw [hΓγ, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc (γ t),
          obs_sq_one h hx, Matrix.mul_one]

/-- **The step, general form.** For every real unit vector `x`, both systems applying `Γ(x)` take the
line state of `t` to `∑_s (2 x_t x_s - δ_st)` times the line state of `s`. -/
theorem step_eq_sum (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {x : Fin 5 → ℝ}
    (hx : ∑ t, x t ^ 2 = 1) (t : Fin 5) :
    obs γ x * (γ t * Ω.B) * (obs γ x)ᵀ =
      ∑ s, (2 * (x t : ℂ) * (x s : ℂ) - if s = t then 1 else 0) • (γ s * Ω.B) := by
  rw [step_eq Ω h hx t]
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Matrix.sub_mul, Matrix.smul_mul]
  congr 1
  rw [obs, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_mul, smul_smul]

/-- **The step on `M`**: with the unchanged observable of `M`, the line state of `t ∈ M` goes to
`∑_{s ∈ M} (2/m - δ_st)` times the line state of `s`. -/
theorem step_eq_unchanged (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) {t : Fin 5} (ht : t ∈ M) :
    obs γ x * (γ t * Ω.B) * (obs γ x)ᵀ =
      ∑ s ∈ M, ((2 : ℂ) / M.card - if s = t then 1 else 0) • (γ s * Ω.B) := by
  rw [step_eq_sum Ω h hx1 t]
  calc ∑ s, (2 * (x t : ℂ) * (x s : ℂ) - if s = t then 1 else 0) • (γ s * Ω.B)
      = ∑ s ∈ M, (2 * (x t : ℂ) * (x s : ℂ) - if s = t then 1 else 0) • (γ s * Ω.B) := by
        refine (Finset.sum_subset (Finset.subset_univ M) fun s _ hs => ?_).symm
        have hst : s ≠ t := fun e => hs (e ▸ ht)
        rw [hx0 s hs, if_neg hst]
        simp
    _ = ∑ s ∈ M, ((2 : ℂ) / M.card - if s = t then 1 else 0) • (γ s * Ω.B) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [mul_assoc, ← Complex.ofReal_mul, mul_coeff_eq h hM hx0 hx1 hU hs ht]
        congr 1
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
        ring

/-- The same on the records: the stepped line state is a combination of the line states of `M`. -/
theorem stepped_eq_unchanged (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ}
    (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) {t : Fin 5}
    (ht : t ∈ M) :
    stepped Ω h x hx1 t = ∑ s ∈ M, ((2 : ℂ) / M.card - if s = t then 1 else 0) • lineState Ω h s := by
  rw [stepped_eq, step_eq_unchanged Ω h hM hx0 hx1 hU ht]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lineState_eq]

/-- The lines of `M` in increasing order. -/
noncomputable def lineOf (M : Finset (Fin 5)) (i : Fin M.card) : Fin 5 :=
  M.orderEmbOfFin rfl i

/-- **The junction on `M`**: the matrix of the step on the line states of `M`, by overlaps: its entry
`(i, j)` is the overlap of the line state of the `i`-th line of `M` with the stepped line state of the
`j`-th. -/
noncomputable def junction (Ω : PairState 4) (h : IsFrame J γ) (M : Finset (Fin 5))
    (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1) : Matrix (Fin M.card) (Fin M.card) ℂ :=
  Matrix.of fun i j => overlap (lineState Ω h (lineOf M i)) (stepped Ω h x hx (lineOf M j))

/-- **The junction, general form**: `2 x_a x_b - δ_ab`, the reflection `2 x xᵀ - 1`. -/
theorem junction_apply (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) (M : Finset (Fin 5)) (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1)
    (i j : Fin M.card) :
    junction Ω h M x hx i j =
      2 * (x (lineOf M i) : ℂ) * (x (lineOf M j) : ℂ) - if lineOf M i = lineOf M j then 1 else 0 := by
  rw [junction, Matrix.of_apply, lineState_eq, stepped_eq, step_eq Ω h hx, overlap_lines Ω hJ h,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, trace_mul_obs h,
    trace_mul_of_rel h.rel, smul_eq_mul]
  split_ifs <;> ring

theorem ones_mul_ones (m : ℕ) :
    Problem.Tables.ones m ℂ * Problem.Tables.ones m ℂ = (m : ℂ) • Problem.Tables.ones m ℂ := by
  ext i j
  simp [Matrix.mul_apply, Problem.Tables.ones]

theorem reflection_mul_self {m : ℕ} (hm : m ≠ 0) :
    ((2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1) * ((2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1) =
      1 := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have ha : (2 / (m : ℂ)) * ((2 / (m : ℂ)) * m) = 2 / (m : ℂ) + 2 / (m : ℂ) := by
    rw [div_mul_cancel₀ (2 : ℂ) hm']
    ring
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    ones_mul_ones, smul_smul, ha, add_smul]
  abel

theorem reflection_conjTranspose (m : ℕ) :
    ((2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1)ᴴ = (2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1 := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Problem.Tables.ones, Matrix.one_apply, smul_eq_mul,
    mul_one]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    simp

theorem reflection_commutesPerm (m : ℕ) :
    Problem.Tables.CommutesPerm ((2 / (m : ℂ)) • Problem.Tables.ones m ℂ - 1) := by
  intro σ
  have h1 : Problem.Tables.ones m ℂ * σ.permMatrix ℂ = Problem.Tables.ones m ℂ := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Problem.Tables.ones]
  have h2 : σ.permMatrix ℂ * Problem.Tables.ones m ℂ = Problem.Tables.ones m ℂ := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Problem.Tables.ones]
  rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem card_ne_zero_of {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5) : M.card ≠ 0 := by
  rcases hM with h3 | h5
  · rw [h3]; norm_num
  · rw [h5]; norm_num

/-- **The junction on `M` is `2P - 1`**: `(2/m) 𝐉 - 1`, for the observable that no renaming changes. -/
theorem junction_eq (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) :
    junction Ω h M x hx1 = (2 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ - 1 := by
  have hJ := PairState.isPairing_of_solution Ω hrec hmin
  ext i j
  have hi : lineOf M i ∈ M := Finset.orderEmbOfFin_mem M rfl i
  have hj : lineOf M j ∈ M := Finset.orderEmbOfFin_mem M rfl j
  have hinj : lineOf M i = lineOf M j ↔ i = j := (M.orderEmbOfFin rfl).injective.eq_iff
  rw [junction_apply Ω hJ h M x hx1 i j, mul_assoc, ← Complex.ofReal_mul,
    mul_coeff_eq h hM hx0 hx1 hU hj hi]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Problem.Tables.ones, Matrix.one_apply, smul_eq_mul,
    mul_one]
  by_cases hij : i = j
  · rw [if_pos (hinj.2 hij), if_pos hij]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    ring
  · rw [if_neg (fun e => hij (hinj.1 e)), if_neg hij]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    ring

/-- Corollary: the junction is unitary. -/
theorem junction_unitary (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) :
    (junction Ω h M x hx1)ᴴ * junction Ω h M x hx1 = 1 := by
  rw [junction_eq Ω hrec hmin h hM hx0 hx1 hU, reflection_conjTranspose,
    reflection_mul_self (card_ne_zero_of hM)]

/-- Corollary: the junction squares to one. -/
theorem junction_mul_self (Ω : PairState 4) (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) :
    junction Ω h M x hx1 * junction Ω h M x hx1 = 1 := by
  rw [junction_eq Ω hrec hmin h hM hx0 hx1 hU, reflection_mul_self (card_ne_zero_of hM)]

/-- Corollary: the junction commutes with every permutation of the lines of `M`. -/
theorem junction_commutesPerm (Ω : PairState 4) (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) :
    Problem.Tables.CommutesPerm (junction Ω h M x hx1) := by
  rw [junction_eq Ω hrec hmin h hM hx0 hx1 hU]
  exact reflection_commutesPerm M.card

/-! ### The sign of the step -/

theorem operationOf_stepRecord (h : IsFrame J γ) (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1)
    (p : Participant) : operationOf p (stepRecord h x hx) = obs γ x := by
  cases p <;> simp [stepRecord, operationOf, oneReading]

/-- **The two signs are one operation of the pair**: no record tells the step with `Γ(-x)` from the step
with `Γ(x)` apart. -/
theorem step_same_operation (Ω : PairState 4) (h : IsFrame J γ) (x : Fin 5 → ℝ)
    (hx : ∑ t, x t ^ 2 = 1) (hx' : ∑ t, (-x t) ^ 2 = 1) :
    (Ω.description Bool).segments.Indistinguishable (stepRecord h (fun t => -x t) hx')
      (stepRecord h x hx) := by
  rintro ⟨u, w⟩
  have e : Ω.after (u ++ stepRecord h (fun t => -x t) hx' ++ w) =
      Ω.after (u ++ stepRecord h x hx ++ w) := by
    unfold PairState.after
    simp only [operationOf_append', operationOf_stepRecord, obs_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.transpose_neg, neg_neg]
  show (Ω.after (u ++ stepRecord h (fun t => -x t) hx' ++ w) *
      (Ω.after (u ++ stepRecord h (fun t => -x t) hx' ++ w))ᴴ).trace.re =
    (Ω.after (u ++ stepRecord h x hx ++ w) * (Ω.after (u ++ stepRecord h x hx ++ w))ᴴ).trace.re
  rw [e]

/-- **The sign of the step.** Two unchanged observables of `M` (the two signs of statement 2) give the
same step. -/
theorem stepped_sign (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {x x' : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) (hx0' : ∀ t, t ∉ M → x' t = 0)
    (hx1' : ∑ t, x' t ^ 2 = 1) (hU' : UnchangedOn γ M x') (t : Fin 5) :
    stepped Ω h x' hx1' t = stepped Ω h x hx1 t := by
  obtain ⟨c, hc, hxc⟩ := (unchangedOn_iff h hM hx0 hx1).1 hU
  obtain ⟨c', hc', hxc'⟩ := (unchangedOn_iff h hM hx0' hx1').1 hU'
  have hcc : c' = c ∨ c' = -c := by
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · left; rfl
    · right; rfl
    · right; rw [neg_neg]
    · left; rfl
  have hobs : obs γ x' = obs γ x ∨ obs γ x' = -obs γ x := by
    rcases hcc with hcc | hcc
    · left
      congr 1
      funext s
      by_cases hs : s ∈ M
      · rw [hxc' s hs, hxc s hs, hcc]
      · rw [hx0' s hs, hx0 s hs]
    · right
      rw [← obs_neg]
      congr 1
      funext s
      by_cases hs : s ∈ M
      · rw [hxc' s hs, hxc s hs, hcc]
      · rw [hx0' s hs, hx0 s hs, neg_zero]
  rw [stepped_eq, stepped_eq]
  rcases hobs with e | e
  · rw [e]
  · rw [e, Matrix.transpose_neg]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem junction_sign (Ω : PairState 4) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {x x' : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) (hx0' : ∀ t, t ∉ M → x' t = 0)
    (hx1' : ∑ t, x' t ^ 2 = 1) (hU' : UnchangedOn γ M x') :
    junction Ω h M x' hx1' = junction Ω h M x hx1 := by
  ext i j
  simp only [junction, Matrix.of_apply,
    stepped_sign Ω h hM hx0 hx1 hU hx0' hx1' hU' (lineOf M j)]

/-! ## 4. The next line: a probability of records of the pair -/

/-- Both systems test the line `s` and both read `b`. -/
noncomputable def readRecord (h : IsFrame J γ) (s : Fin 5) (b : Bool) :
    List (Participant × Instrument 4 Bool × Bool) :=
  [(Participant.first, lineTest h s, b), (Participant.second, lineTest h s, b)]

theorem after_read (Ω : PairState 4) (h : IsFrame J γ) (l : List (Participant × Instrument 4 Bool × Bool))
    (s : Fin 5) (b : Bool) :
    Ω.after (l ++ readRecord h s b) = testMat γ s b * Ω.after l * (testMat γ s b)ᵀ := by
  have e : l ++ readRecord h s b =
      (l ++ [(Participant.first, lineTest h s, b)]) ++ [(Participant.second, lineTest h s, b)] := by
    simp [readRecord]
  rw [e, Ω.after_append_second, Ω.after_append_first]
  rfl

/-- **The probability that both read the line `s` alike after the step from the line `t`**, given the
record that prepared it: the sum of the probabilities of the two records with equal readings, divided by
the probability of the prepared record. -/
noncomputable def nextLine (Ω : PairState 4) (h : IsFrame J γ) (x : Fin 5 → ℝ)
    (hx : ∑ t, x t ^ 2 = 1) (t s : Fin 5) : ℝ :=
  (∑ b : Bool, (Ω.description Bool).prob (prepRecord h x hx t ++ readRecord h s b)) /
    (Ω.description Bool).prob (prepRecord h x hx t)

/-- The prepared record has the probability one. -/
theorem prob_prep (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B)) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1) (t : Fin 5) :
    (Ω.description Bool).prob (prepRecord h x hx t) = 1 := by
  show (Ω.after (prepRecord h x hx t) * (Ω.after (prepRecord h x hx t))ᴴ).trace.re = 1
  rw [prepRecord, after_step, after_lineRecord, PairState.trace_conj_unitary (obs_unitary h hx),
    trace_half hJ, line_unitary h t, Matrix.trace_one, Fintype.card_fin]
  norm_num

theorem trace_testMat_B (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B)) (h : IsFrame J γ)
    (s : Fin 5) (b : Bool) :
    ((testMat γ s b * Ω.B) * (testMat γ s b * Ω.B)ᴴ).trace = ((1 / 2 : ℝ) : ℂ) := by
  rw [trace_half hJ, testMat_herm h s b, testMat_mul_self h s b, trace_testMat h s b]
  push_cast
  norm_num

/-- The probability of the record with the step from `t` and both readings `b` of the line `s`. -/
theorem prob_agree (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B)) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1) (t s : Fin 5) (b : Bool) :
    (Ω.description Bool).prob (prepRecord h x hx t ++ readRecord h s b) =
      (2 * x t * x s - if s = t then 1 else 0) ^ 2 / 2 := by
  have hK : testMat γ s b * ((2 * (x t : ℂ)) • obs γ x - γ t) * testMat γ s b =
      ((readSign b * (2 * x t * x s - if s = t then 1 else 0) : ℝ) : ℂ) • testMat γ s b := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, testMat_mul_obs_mul h s b x,
      testMat_line h s t b, smul_smul]
    by_cases hts : t = s
    · rw [if_pos hts, ← sub_smul]
      congr 1
      rw [if_pos hts.symm]
      push_cast
      ring
    · rw [if_neg hts, sub_zero]
      congr 1
      rw [if_neg (Ne.symm hts)]
      push_cast
      ring
  have hafter : Ω.after (prepRecord h x hx t ++ readRecord h s b) =
      ((readSign b * (2 * x t * x s - if s = t then 1 else 0) : ℝ) : ℂ) • (testMat γ s b * Ω.B) := by
    rw [after_read, prepRecord, after_step, after_lineRecord, step_eq Ω h hx t]
    calc testMat γ s b * (((2 * (x t : ℂ)) • obs γ x - γ t) * Ω.B) * (testMat γ s b)ᵀ
        = testMat γ s b * ((2 * (x t : ℂ)) • obs γ x - γ t) * (Ω.B * (testMat γ s b)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = testMat γ s b * ((2 * (x t : ℂ)) • obs γ x - γ t) * testMat γ s b * Ω.B := by
          rw [B_mul_testMat Ω h s b]
          simp only [Matrix.mul_assoc]
      _ = ((readSign b * (2 * x t * x s - if s = t then 1 else 0) : ℝ) : ℂ) •
            (testMat γ s b * Ω.B) := by
          rw [hK, Matrix.smul_mul]
  have hc : star ((readSign b * (2 * x t * x s - if s = t then 1 else 0) : ℝ) : ℂ) =
      ((readSign b * (2 * x t * x s - if s = t then 1 else 0) : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.conj_ofReal]
  show (Ω.after (prepRecord h x hx t ++ readRecord h s b) *
      (Ω.after (prepRecord h x hx t ++ readRecord h s b))ᴴ).trace.re = _
  rw [hafter, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, trace_testMat_B Ω hJ h s b, hc, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hσ := readSign_mul_self b
  calc readSign b * (2 * x t * x s - if s = t then 1 else 0) *
        (readSign b * (2 * x t * x s - if s = t then 1 else 0)) * (1 / 2)
      = (readSign b * readSign b) * (2 * x t * x s - if s = t then 1 else 0) ^ 2 / 2 := by ring
    _ = (2 * x t * x s - if s = t then 1 else 0) ^ 2 / 2 := by rw [hσ, one_mul]

/-- **The next line, general form**: for every real unit `x`, `(2 x_t x_s - δ_st)²`. -/
theorem nextLine_eq (Ω : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B)) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    (x : Fin 5 → ℝ) (hx : ∑ t, x t ^ 2 = 1) (t s : Fin 5) :
    nextLine Ω h x hx t s = (2 * x t * x s - if s = t then 1 else 0) ^ 2 := by
  rw [nextLine, prob_prep Ω hJ h x hx t, div_one, Fintype.sum_bool, prob_agree Ω hJ h x hx t s true,
    prob_agree Ω hJ h x hx t s false]
  ring

/-- **Another line of `M`**: `4/m²`. -/
theorem nextLine_ne (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x)
    {s t : Fin 5} (hs : s ∈ M) (ht : t ∈ M) (hst : s ≠ t) :
    nextLine Ω h x hx1 t s = 4 / (M.card : ℝ) ^ 2 := by
  rw [nextLine_eq Ω (PairState.isPairing_of_solution Ω hrec hmin) h x hx1 t s, if_neg hst, mul_assoc,
    mul_coeff_eq h hM hx0 hx1 hU hs ht]
  ring

/-- **The same line**: `(1 - 2/m)²`. -/
theorem nextLine_self (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x)
    {t : Fin 5} (ht : t ∈ M) :
    nextLine Ω h x hx1 t t = (1 - 2 / (M.card : ℝ)) ^ 2 := by
  rw [nextLine_eq Ω (PairState.isPairing_of_solution Ω hrec hmin) h x hx1 t t, if_pos rfl, mul_assoc,
    mul_coeff_eq h hM hx0 hx1 hU ht ht]
  ring

/-- **No line outside `M`**. -/
theorem nextLine_out (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} {x : Fin 5 → ℝ}
    (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) {s t : Fin 5} (hs : s ∉ M) (ht : t ∈ M) :
    nextLine Ω h x hx1 t s = 0 := by
  have hst : s ≠ t := fun e => hs (e ▸ ht)
  rw [nextLine_eq Ω (PairState.isPairing_of_solution Ω hrec hmin) h x hx1 t s, hx0 s hs, if_neg hst]
  ring

/-- **Over the lines of `M` the probabilities add up to one.** -/
theorem sum_nextLine (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x)
    {t : Fin 5} (ht : t ∈ M) :
    ∑ s ∈ M, nextLine Ω h x hx1 t s = 1 := by
  have hrest : ∑ s ∈ M.erase t, nextLine Ω h x hx1 t s = ∑ s ∈ M.erase t, (4 / (M.card : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun s hs => nextLine_ne Ω hrec hmin h hM hx0 hx1 hU
      (Finset.mem_of_mem_erase hs) ht (Finset.ne_of_mem_erase hs)
  rw [← Finset.add_sum_erase M _ ht, nextLine_self Ω hrec hmin h hM hx0 hx1 hU ht, hrest,
    Finset.sum_const, Finset.card_erase_of_mem ht, nsmul_eq_mul]
  rcases hM with h3 | h5
  · rw [h3]; norm_num
  · rw [h5]; norm_num

/-- **Given that the line changes**, each other line of `M` has the probability `1/(m - 1)`. -/
theorem nextLine_given_change (Ω : PairState 4) (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : UnchangedOn γ M x) {s t : Fin 5} (hs : s ∈ M) (ht : t ∈ M)
    (hst : s ≠ t) :
    nextLine Ω h x hx1 t s / ∑ s' ∈ M.erase t, nextLine Ω h x hx1 t s' = 1 / ((M.card : ℝ) - 1) := by
  have hrest : ∑ s' ∈ M.erase t, nextLine Ω h x hx1 t s' = ∑ s' ∈ M.erase t, (4 / (M.card : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun s' hs' => nextLine_ne Ω hrec hmin h hM hx0 hx1 hU
      (Finset.mem_of_mem_erase hs') ht (Finset.ne_of_mem_erase hs')
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem ht, nsmul_eq_mul,
    nextLine_ne Ω hrec hmin h hM hx0 hx1 hU hs ht hst]
  rcases hM with h3 | h5
  · rw [h3]; norm_num
  · rw [h5]; norm_num

/-- **Five lines**: `4/25` for another line, `9/25` for the same, `1/4` for each other line given a
change. -/
theorem nextLine_five (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (h : IsFrame ((2 : ℂ) • Ω.B) γ) {x : Fin 5 → ℝ} (hx1 : ∑ t, x t ^ 2 = 1)
    (hU : UnchangedOn γ Finset.univ x) {s t : Fin 5} (hst : s ≠ t) :
    nextLine Ω h x hx1 t s = 4 / 25 ∧ nextLine Ω h x hx1 t t = 9 / 25 ∧
      nextLine Ω h x hx1 t s / ∑ s' ∈ Finset.univ.erase t, nextLine Ω h x hx1 t s' = 1 / 4 := by
  have hM : (Finset.univ : Finset (Fin 5)).card = 3 ∨ (Finset.univ : Finset (Fin 5)).card = 5 :=
    Or.inr (by simp)
  have hx0 : ∀ t, t ∉ (Finset.univ : Finset (Fin 5)) → x t = 0 :=
    fun t ht => absurd (Finset.mem_univ t) ht
  have hc : ((Finset.univ : Finset (Fin 5)).card : ℝ) = 5 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [nextLine_ne Ω hrec hmin h hM hx0 hx1 hU (Finset.mem_univ s) (Finset.mem_univ t) hst, hc]
    norm_num
  · rw [nextLine_self Ω hrec hmin h hM hx0 hx1 hU (Finset.mem_univ t), hc]
    norm_num
  · rw [nextLine_given_change Ω hrec hmin h hM hx0 hx1 hU (Finset.mem_univ s) (Finset.mem_univ t)
      hst, hc]
    norm_num

end Step

/-! ## The headline theorems on the pair -/

namespace PairState

open Step

/-- **The lines are alike** (statement 1, even renamings). For a pair that is reciprocal and has the
smallest shared measurement, a frame `γ` of its pairing and an even permutation `π` of the five lines:
one unitary change of names `V` carries every line to its image and keeps the pair; it carries the test of
every line to the test of its image; with every instrument of either participant renamed by `V`, every
record keeps its probability, the renaming is an exchange of the settings, and the description reproduces
itself. -/
theorem relabel_equivalent (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsFrame ((2 : ℂ) • Ω.B) γ) {π : Equiv.Perm (Fin 5)}
    (hπ : Equiv.Perm.sign π = 1) :
    ∃ (V : Matrix (Fin 4) (Fin 4) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ),
      (∀ t, γ (π t) = V * γ t * Vᴴ) ∧ Ω.B = V * Ω.B * Vᵀ ∧
      (∀ t, Instrument.conj hV (lineTest h t) = lineTest h (π t)) ∧
      ∀ (O : Type) [Fintype O],
        (∀ l : List (Participant × Instrument 4 O × O),
          (Ω.description O).prob (rename hV l) = (Ω.description O).prob l) ∧
        (∃ g : (Ω.description O).settings.Exchange,
          ∀ a, g.onThings a = (a.1, Instrument.conj hV a.2)) ∧
        (Ω.description O).Reproduces (Ω.description O) := by
  have hJ := isPairing_of_solution Ω hrec hmin
  obtain ⟨V, hV, hγV, hJV⟩ := exists_unitary_even hJ h hπ
  have hB : Ω.B = V * Ω.B * Vᵀ := B_eq_of_two hJV
  refine ⟨V, hV, hγV, hB, fun t => conj_lineTest h hV hγV t, ?_⟩
  intro O _
  exact ⟨prob_rename Ω hV hB O, ⟨renameExchange Ω hV hB O, fun a => rfl⟩,
    reproduces_rename Ω hV hB O⟩

/-- **Odd renamings** (statement 1(d)). No unitary carries every line to its image. One unitary `V`
keeping the pair carries every line to the negative of its image: it carries the test of every line to
the test of its image with the two readings exchanged, and every record keeps its probability when every
instrument is renamed by `V`. The renamed frame names the other quotient of the signed words. -/
theorem relabel_odd (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsFrame ((2 : ℂ) • Ω.B) γ) {π : Equiv.Perm (Fin 5)}
    (hπ : Equiv.Perm.sign π = -1) :
    (¬ ∃ V ∈ Matrix.unitaryGroup (Fin 4) ℂ, ∀ t, γ (π t) = V * γ t * Vᴴ) ∧
      (∃ (V : Matrix (Fin 4) (Fin 4) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ),
        (∀ t, -γ (π t) = V * γ t * Vᴴ) ∧ Ω.B = V * Ω.B * Vᵀ ∧
        (∀ t b, (Instrument.conj hV (lineTest h t)).1 b = (lineTest h (π t)).1 (!b)) ∧
        ∀ (O : Type) [Fintype O] (l : List (Participant × Instrument 4 O × O)),
          (Ω.description O).prob (rename hV l) = (Ω.description O).prob l) ∧
      ∀ e : ZMod 2, (isFrame_comp h π).words (nU e) = h.words (nU (e + 1)) := by
  have hJ := isPairing_of_solution Ω hrec hmin
  refine ⟨not_exists_unitary_odd hJ h hπ, ?_, words_comp_odd h hπ⟩
  obtain ⟨V, hV, hγV, hJV⟩ := exists_unitary_odd hJ h hπ
  have hB : Ω.B = V * Ω.B * Vᵀ := B_eq_of_two hJV
  refine ⟨V, hV, hγV, hB, fun t b => conj_lineTest_odd h hV hγV t b, ?_⟩
  intro O _ l
  exact prob_rename Ω hV hB O l

end PairState

end ClosedDescription
