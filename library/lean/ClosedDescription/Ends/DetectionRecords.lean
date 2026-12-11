import Mathlib
import Problem.Graph
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Ends.Reference
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.History.Strengths
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.RegisteredStrengths
import ClosedDescription.Ends.Detection
import ClosedDescription.Ends.TwoDetectors

/-!
# The probability of a detection, on records

A record of a detection names the transition on which it lies (one of the `320` turns of the walk) and the
state of each of the two ends, among `n`. Which transition it is, among those that the exchanges of the walk
carry into each other, is a name; which state an end is in is a name, at each end by itself. A weight on the
records that every one of these changes keeps is therefore uniform, and the weight of an event is its number
of records over the number of all, times the total. For the events of the four frames this is the registered
weight `π = s · Tr[Π (T ⊗ T)] · c`, `T = (a/n) 1`, at `c = 1`.

* **A kept weight is uniform.** A weight on a finite set kept by a family of permutations that carries every
  point to every point is constant, and its sum over `S` is `|S|/|X|` of the total (`uniform_of_transitive`).
  All kept weights are constant exactly when the family keeps no set but the empty one and the whole
  (`kept_const_iff`); a family with two orbits keeps a weight that is not constant (`two_orbits`).
* **The two ends.** A weight on the pairs of states that the renamings of each end keep is constant
  (`ends_const`); the renamings of both ends together keep the weight of equal states, which is not constant
  (`ends_together_not_const`). With the total `a²` the sums over equal and over unequal states are
  `Tr[Π₊ (T ⊗ T)]` and `Tr[(1 - Π₊)(T ⊗ T)]` (`ends_sums_of_const`, `ends_sums`).
* **The records of one detection.** A weight on `(transition, state, state)` kept by the exchanges of the walk
  and by the renamings of each end is constant (`records_const`); its sum over `T × P` is
  `(|T|/|R|)(|P|/n²)` times its sum over `R` when `T ⊆ R` (`sum_records`), indeed whenever `R` is not empty
  or `T` is (`sum_records_of_nonempty`); for `R = ∅` and `T ≠ ∅` it fails (`sum_records_needs_subset`).
* **The four frames.** On the `296` transitions that start outside the reference of a turn (`outside`) and
  the `60` of them along its line (`outsideAlong`), with the total `a²` on the records outside: the sum over
  equal states is the registered weight of three marked lines on the `296` and of two on the `60`
  (`frame_records`); with one state the sum is that of no marked line (`frame_zero_records`). For one marked
  line a record carries two transitions, one for each system: the sum over unequal states is the registered
  weight of one marked line for `n ≥ 2` (`frame_one_records`); with one state it is `0` while the registered
  weight is `(1/296)² a²` (`frame_one_one_state`); with no state every side is `0` (`frames_no_state`).
* **At the solution.** The recurrence factor multiplies the registered weight (`registeredWeight_eq_mul`);
  at the numbers of the solution the four sums are the four weights (`three_at_solution`,
  `two_at_solution`, `one_at_solution`, `zero_at_solution`).
* **The states of the meeting.** The joint outcomes with as many lines as the lines on which the two systems
  meet number `1, 10, 10, 0`: the numbers of states of no and of one marked line, the `n = 10` of the
  solution, and none with three lines, where the `8` states come from the solution alone (`meeting_counts`).
* **The strength from the weight.** Where the sign `(-1)^{|S_d|}` is `1` the strength is the registered
  weight; where it is `-1` the strength is its square root (`strengths_from_weights`).

The records, the four frames and the states of the meeting together: `detection_on_records`.

Thing: a detection of a transition: the transition on which it lies and the states of the two ends.
Unknown: the weight of a record.
Uses: `Detection.KeptByExchanges`, `Detection.eq_of_kept`; `Reference.reference`, `Reference.counts_outside`; `RestEnergy.Turn`; `EndpointWeights.share`, `EndpointWeights.share_three`, `EndpointWeights.registeredWeight`, `EndpointWeights.plusEffect`, `EndpointWeights.uniformEnd`, `EndpointWeights.trace_plus_uniform`, `EndpointWeights.trace_minus_uniform`, `EndpointWeights.weightZero` to `EndpointWeights.weightThree`, `EndpointWeights.weightZero_eq`, `EndpointWeights.retModulus`, `EndpointWeights.retProb`, `EndpointWeights.joint_solution`, `EndpointWeights.thetaSign`, `EndpointWeights.thetaSign_values`, `EndpointWeights.markedLines`, `EndpointWeights.card_markedLines`, `EndpointWeights.sign_markedLines`; `TwoDetectors.frameTest`, `TwoDetectors.frameTest_zero_one`, `TwoDetectors.frameTest_one`, `TwoDetectors.frameTest_two`, `TwoDetectors.frameTest_three`, `TwoDetectors.weights_frameTest`; `RegisteredStrengths.strengths_registered`, `RegisteredStrengths.strengthThree_eq_sqrt`; `Strengths.strengthZero` to `Strengths.strengthThree`, `Strengths.stepNorm`; `Recurrence.meanLogTransmission`, `Recurrence.historyMatrix`, `Recurrence.roundTrip`, `Recurrence.historyLength`; `Problem.Graph.Vtx`, `Problem.Graph.Flag`, `Problem.Graph.B`, `Problem.Graph.vEmpty`; Mathlib (permutations, finite sums, Kronecker products, traces).
Gives: `uniform_of_transitive`, `kept_const_iff`, `two_orbits`; `ends_const`, `ends_together_not_const`, `ends_sums`; `records_const`, `sum_records`, `sum_records_needs_subset`; `outside`, `outsideAlong`, `frame_records`, `frame_zero_records`, `frame_one_records`, `frame_one_one_state`; `registeredWeight_eq_mul`, `three_at_solution`, `two_at_solution`, `one_at_solution`, `zero_at_solution`; `meeting_counts`; `strengths_from_weights`; `detection_on_records`.
-/

namespace ClosedDescription.DetectionRecords

open Matrix (trace)
open scoped Kronecker

noncomputable section

/-! ## A weight that every change keeps is uniform -/

/-- **A weight kept by a family of changes that carries every point to every point is uniform**, and its
sum over a set is the number of the set over the number of all, times the total. -/
theorem uniform_of_transitive {X : Type*} [Fintype X] (G : Set (Equiv.Perm X))
    (hG : ∀ x y : X, ∃ g ∈ G, g x = y) (w : X → ℝ) (hw : ∀ g ∈ G, ∀ x, w (g x) = w x) :
    (∀ x y, w x = w y) ∧
      ∀ S : Finset X, ∑ x ∈ S, w x = (S.card : ℝ) / Fintype.card X * ∑ y, w y := by
  have hc : ∀ x y, w x = w y := by
    intro x y
    obtain ⟨g, hg, rfl⟩ := hG x y
    exact (hw g hg x).symm
  refine ⟨hc, fun S => ?_⟩
  by_cases hX : Fintype.card X = 0
  · have hS : S.card = 0 := by
      have := Finset.card_le_univ S
      omega
    rw [Finset.card_eq_zero.1 hS, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
  · obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hX)
    obtain ⟨c, hwc⟩ : ∃ c, ∀ x, w x = c := ⟨w x₀, fun x => hc x x₀⟩
    have hX' : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hX
    simp only [hwc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hX']
    ring

/-- **All the weights that a family keeps are constant exactly when the family keeps no set but the empty
one and the whole** (the family has one orbit). -/
theorem kept_const_iff {X : Type*} (G : Set (Equiv.Perm X)) :
    (∀ w : X → ℝ, (∀ g ∈ G, ∀ x, w (g x) = w x) → ∀ x y, w x = w y) ↔
      ∀ A : Set X, (∀ g ∈ G, ∀ x, g x ∈ A ↔ x ∈ A) → ∀ x y, x ∈ A → y ∈ A := by
  classical
  constructor
  · intro h A hA x y hx
    have hw := h (fun z => if z ∈ A then 1 else 0) (fun g hg z => by simp only [hA g hg z]) x y
    by_contra hy
    simp [hx, hy] at hw
  · intro h w hw x y
    have hy : y ∈ {z | w z = w x} :=
      h {z | w z = w x} (fun g hg z => by simp only [Set.mem_ofPred_eq, hw g hg z]) x y
        (show w x = w x from rfl)
    have hy' : w y = w x := hy
    exact hy'.symm

/-- **A family with two orbits keeps a weight that is not constant**: on four points the family of the
identity and `(0 1)(2 3)` does not carry `0` to `2`, and keeps `⌊x/2⌋`. -/
theorem two_orbits :
    ∃ (G : Set (Equiv.Perm (Fin 4))) (w : Fin 4 → ℝ),
      (¬ ∀ x y : Fin 4, ∃ g ∈ G, g x = y) ∧ (∀ g ∈ G, ∀ x, w (g x) = w x) ∧ ¬ ∀ x y, w x = w y := by
  refine ⟨{1, Equiv.swap 0 1 * Equiv.swap 2 3}, fun x => ((x.val / 2 : ℕ) : ℝ), ?_, ?_, ?_⟩
  · intro h
    obtain ⟨g, hg, hgx⟩ := h 0 2
    rcases hg with rfl | rfl
    · exact absurd hgx (by decide)
    · exact absurd hgx (by decide)
  · rintro g (rfl | rfl) x
    · rfl
    · have hx : ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x).val / 2 =
          x.val / 2 := by
        revert x
        decide
      exact congrArg (fun k : ℕ => (k : ℝ)) hx
  · intro h
    have h02 : (((0 : Fin 4).val / 2 : ℕ) : ℝ) = (((2 : Fin 4).val / 2 : ℕ) : ℝ) := h 0 2
    have hne : (0 : Fin 4).val / 2 ≠ (2 : Fin 4).val / 2 := by decide
    exact hne (by exact_mod_cast h02)

/-! ## The two ends -/

/-- **The two ends**: a weight on the pairs of states that the renamings of each end separately keep is
constant. -/
theorem ends_const {n : ℕ} (m : Fin n → Fin n → ℝ)
    (hm : ∀ (σ σ' : Equiv.Perm (Fin n)) y z, m (σ y) (σ' z) = m y z) :
    ∀ y z y' z', m y z = m y' z' := by
  intro y z y' z'
  have h := hm (Equiv.swap y y') (Equiv.swap z z') y z
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at h
  exact h.symm

/-- **The renamings of the two ends together do not make a weight uniform**: the weight of equal states is
kept by every common renaming of the two ends and is not constant (from two states on). -/
theorem ends_together_not_const (n : ℕ) (hn : 2 ≤ n) :
    (∀ (σ : Equiv.Perm (Fin n)) (y z : Fin n),
        (if σ y = σ z then (1 : ℝ) else 0) = if y = z then 1 else 0) ∧
      ¬ ∀ y z y' z' : Fin n, (if y = z then (1 : ℝ) else 0) = if y' = z' then 1 else 0 := by
  refine ⟨fun σ y z => ?_, fun h => ?_⟩
  · by_cases hyz : y = z
    · subst hyz
      simp
    · have hσ : σ y ≠ σ z := fun e => hyz (σ.injective e)
      simp [hyz, hσ]
  · have h01 := h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    simp at h01

/-- The sum over unequal states is the total less the sum over equal states. -/
theorem sum_unequal {n : ℕ} (m : Fin n → Fin n → ℝ) :
    ∑ y, ∑ z, (if y = z then 0 else m y z) = ∑ y, ∑ z, m y z - ∑ y, m y y := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∑ z, (if y = z then 0 else m y z) + ∑ z, (if y = z then m y z else 0) = ∑ z, m y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  have h2 : ∑ z, (if y = z then m y z else 0) = m y y := by
    rw [Finset.sum_ite_eq]
    simp
  linarith

/-- With `K n² c = a²`: `a²/n = K n c`. -/
theorem div_of_total {n : ℕ} (hn : n ≠ 0) (K c a : ℝ) (h : K * (n * (n * c)) = a ^ 2) :
    a ^ 2 / n = K * (n * c) := by
  rw [← h, div_eq_iff (Nat.cast_ne_zero.2 hn)]
  ring

/-- With `K n² c = a²`: `a² (1 - 1/n) = K n² c - K n c`. -/
theorem compl_of_total {n : ℕ} (hn : n ≠ 0) (K c a : ℝ) (h : K * (n * (n * c)) = a ^ 2) :
    a ^ 2 * (1 - 1 / n) = K * (n * (n * c)) - K * (n * c) := by
  rw [mul_sub, mul_one, mul_one_div, div_of_total hn K c a h, ← h]

/-- **The two traces are the sums of a constant weight of total `a²` over equal and over unequal
states**, for every number of states. -/
theorem ends_sums_of_const {n : ℕ} (m : Fin n → Fin n → ℝ) (hm : ∀ y z y' z', m y z = m y' z') (a : ℝ)
    (htot : ∑ y, ∑ z, m y z = a ^ 2) :
    ∑ y, m y y = trace (EndpointWeights.plusEffect n ℝ *
        (EndpointWeights.uniformEnd n a ⊗ₖ EndpointWeights.uniformEnd n a)) ∧
      ∑ y, ∑ z, (if y = z then 0 else m y z) = trace ((1 - EndpointWeights.plusEffect n ℝ) *
        (EndpointWeights.uniformEnd n a ⊗ₖ EndpointWeights.uniformEnd n a)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · constructor <;> simp [Matrix.trace]
  · have hn : n ≠ 0 := hpos.ne'
    obtain ⟨c, hc⟩ : ∃ c, ∀ y z, m y z = c := ⟨m ⟨0, hpos⟩ ⟨0, hpos⟩, fun y z => hm y z _ _⟩
    rw [sum_unequal, EndpointWeights.trace_plus_uniform hn, EndpointWeights.trace_minus_uniform hn]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot ⊢
    have h1 : (1 : ℝ) * (n * (n * c)) = a ^ 2 := (one_mul _).trans htot
    rw [div_of_total hn 1 c a h1, compl_of_total hn 1 c a h1]
    constructor <;> ring

/-- **The same for a weight kept by the renamings of each end.** -/
theorem ends_sums {n : ℕ} (m : Fin n → Fin n → ℝ)
    (hm : ∀ (σ σ' : Equiv.Perm (Fin n)) y z, m (σ y) (σ' z) = m y z) (a : ℝ)
    (htot : ∑ y, ∑ z, m y z = a ^ 2) :
    ∑ y, m y y = trace (EndpointWeights.plusEffect n ℝ *
        (EndpointWeights.uniformEnd n a ⊗ₖ EndpointWeights.uniformEnd n a)) ∧
      ∑ y, ∑ z, (if y = z then 0 else m y z) = trace ((1 - EndpointWeights.plusEffect n ℝ) *
        (EndpointWeights.uniformEnd n a ⊗ₖ EndpointWeights.uniformEnd n a)) :=
  ends_sums_of_const m (ends_const m hm) a htot

/-! ## The records of one detection -/

/-- **A weight on the records of one detection that the exchanges of the walk and the renamings of each end
keep is uniform.** -/
theorem records_const {n : ℕ} (w : RestEnergy.Turn × Fin n × Fin n → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin n)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) :
    ∀ r r', w r = w r' := by
  rintro ⟨τ, y, z⟩ ⟨τ', y', z'⟩
  have h := hσ (Equiv.swap y y') (Equiv.swap z z') τ y z
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at h
  rw [← h]
  exact Detection.eq_of_kept (hτ y' z') τ τ'

/-- **The weight of a set of records**: its number over the number of all, times the total, whenever the
set of all transitions is not empty or the set of transitions of the event is. -/
theorem sum_records_of_nonempty {n : ℕ} (w : RestEnergy.Turn × Fin n × Fin n → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin n)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z))
    (T R : Finset RestEnergy.Turn) (P : Finset (Fin n × Fin n)) (hTR : T.Nonempty → R.Nonempty) :
    ∑ τ ∈ T, ∑ p ∈ P, w (τ, p.1, p.2) =
      (T.card : ℝ) / R.card * ((P.card : ℝ) / (n : ℝ) ^ 2) * ∑ τ ∈ R, ∑ y, ∑ z, w (τ, y, z) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  have hR : (R.card : ℝ) ≠ 0 := by
    have := Finset.card_pos.2 (hTR hT)
    exact_mod_cast this.ne'
  obtain ⟨τ₀, -⟩ := hT
  obtain ⟨p₀, -⟩ := hP
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos p₀.1
    exact_mod_cast this.ne'
  obtain ⟨c, hc⟩ : ∃ c, ∀ r, w r = c := ⟨w (τ₀, p₀.1, p₀.2), fun r => records_const w hτ hσ r _⟩
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hR (pow_ne_zero 2 hn))]
  ring

/-- **The weight of a set of records**, for the transitions of the event among those of all
(`T ⊆ R`): it holds at `R = ∅` and at `n = 0`. -/
theorem sum_records {n : ℕ} (w : RestEnergy.Turn × Fin n × Fin n → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin n)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z))
    (T R : Finset RestEnergy.Turn) (hTR : T ⊆ R) (P : Finset (Fin n × Fin n)) :
    ∑ τ ∈ T, ∑ p ∈ P, w (τ, p.1, p.2) =
      (T.card : ℝ) / R.card * ((P.card : ℝ) / (n : ℝ) ^ 2) * ∑ τ ∈ R, ∑ y, ∑ z, w (τ, y, z) :=
  sum_records_of_nonempty w hτ hσ T R P fun hT => Finset.Nonempty.mono hTR hT

/-- **Without `T ⊆ R` the formula fails at `R = ∅`**: one state, the weight one, one transition, one pair
of states: the left side is `1`, the right side `0`. -/
theorem sum_records_needs_subset :
    ∃ (w : RestEnergy.Turn × Fin 1 × Fin 1 → ℝ) (T : Finset RestEnergy.Turn) (P : Finset (Fin 1 × Fin 1)),
      (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) ∧
        (∀ (σ σ' : Equiv.Perm (Fin 1)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) ∧
        ∑ τ ∈ T, ∑ p ∈ P, w (τ, p.1, p.2) ≠
          (T.card : ℝ) / (∅ : Finset RestEnergy.Turn).card * ((P.card : ℝ) / ((1 : ℕ) : ℝ) ^ 2) *
            ∑ τ ∈ (∅ : Finset RestEnergy.Turn), ∑ y, ∑ z, w (τ, y, z) := by
  refine ⟨fun _ => 1, {⟨((Problem.Graph.vEmpty, 0), 1), by decide⟩}, {(0, 0)}, fun y z => ?_,
    fun _ _ _ _ _ => rfl, ?_⟩
  · intro φ _ τ τ' _ _
    rfl
  · simp

/-! ## The four frames -/

/-- The transitions that start outside the reference of a turn. -/
def outside (e : RestEnergy.Turn) : Finset RestEnergy.Turn :=
  Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e

/-- Those of them along the line of the turn. -/
def outsideAlong (e : RestEnergy.Turn) : Finset RestEnergy.Turn :=
  (outside e).filter fun τ => τ.1.2 = e.1.2

theorem card_outside (e : RestEnergy.Turn) : (outside e).card = 296 :=
  (Reference.counts_outside e).1

theorem card_outsideAlong (e : RestEnergy.Turn) : (outsideAlong e).card = 60 :=
  (Reference.counts_outside e).2.1

theorem share_one : EndpointWeights.share 1 = (1 / 296) ^ 2 := rfl

theorem share_two : EndpointWeights.share 2 = 60 / 296 := rfl

/-- With one state, in the frame of one marked line, the test is the identity. -/
theorem frameTest_one_one : TwoDetectors.frameTest 1 1 = 1 := by
  have h1 : EndpointWeights.thetaSign 1 ≠ 1 := by
    rw [EndpointWeights.thetaSign_values.2.1]
    decide
  rw [TwoDetectors.frameTest, ite_eq_right h1, ite_eq_left (rfl : (1 : ℕ) = 1)]

/-- **Three marked lines and two**: with the total `a²` on the records outside the reference of a turn, the
sum over equal states on the `296` transitions is the registered weight of three marked lines, and on the
`60` of them along the line of the turn that of two. -/
theorem frame_records {n : ℕ} (hn : n ≠ 0) (e : RestEnergy.Turn) (a : ℝ)
    (w : RestEnergy.Turn × Fin n × Fin n → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin n)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z))
    (htot : ∑ τ ∈ outside e, ∑ y, ∑ z, w (τ, y, z) = a ^ 2) :
    ∑ τ ∈ outside e, ∑ y, w (τ, y, y) =
        EndpointWeights.registeredWeight (EndpointWeights.share 3) n (TwoDetectors.frameTest 3 n) a 1 ∧
      ∑ τ ∈ outsideAlong e, ∑ y, w (τ, y, y) =
        EndpointWeights.registeredWeight (EndpointWeights.share 2) n (TwoDetectors.frameTest 2 n) a 1 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨c, hc⟩ : ∃ c, ∀ r, w r = c :=
    ⟨w (e, ⟨0, hpos⟩, ⟨0, hpos⟩), fun r => records_const w hτ hσ r _⟩
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card_outside,
    card_outsideAlong, Nat.cast_ofNat] at htot ⊢
  rw [EndpointWeights.registeredWeight, EndpointWeights.registeredWeight, TwoDetectors.frameTest_three,
    TwoDetectors.frameTest_two, EndpointWeights.trace_plus_uniform hn, div_of_total hn 296 c a htot,
    EndpointWeights.share_three, share_two]
  constructor <;> ring

/-- **No marked line**: with one state, the sum over the records outside the reference of a turn is the
registered weight of no marked line. -/
theorem frame_zero_records (e : RestEnergy.Turn) (a : ℝ) (w : RestEnergy.Turn × Fin 1 × Fin 1 → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin 1)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z))
    (htot : ∑ τ ∈ outside e, ∑ y, ∑ z, w (τ, y, z) = a ^ 2) :
    ∑ τ ∈ outside e, w (τ, 0, 0) =
      EndpointWeights.registeredWeight (EndpointWeights.share 0) 1 (TwoDetectors.frameTest 0 1) a 1 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ r, w r = c := ⟨w (e, 0, 0), fun r => records_const w hτ hσ r _⟩
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card_outside,
    Nat.cast_ofNat, Nat.cast_one, one_mul] at htot ⊢
  rw [TwoDetectors.frameTest_zero_one]
  change _ = EndpointWeights.weightZero a 1
  rw [EndpointWeights.weightZero_eq, mul_one, ← htot]

/-- A weight on the records of two detections, one by each system, each on one transition, that the
exchanges of the walk on each transition and the renamings of each end keep is uniform. -/
theorem pair_records_const {n : ℕ} (w : RestEnergy.Turn × RestEnergy.Turn × Fin n × Fin n → ℝ)
    (hα : ∀ β y z, Detection.KeptByExchanges fun α => w (α, β, y, z))
    (hβ : ∀ α y z, Detection.KeptByExchanges fun β => w (α, β, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin n)) α β y z, w (α, β, σ y, σ' z) = w (α, β, y, z)) :
    ∀ r r', w r = w r' := by
  rintro ⟨α, β, y, z⟩ ⟨α', β', y', z'⟩
  have h := hσ (Equiv.swap y y') (Equiv.swap z z') α β y z
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at h
  rw [← h]
  exact (Detection.eq_of_kept (hα β y' z') α α').trans (Detection.eq_of_kept (hβ α' y' z') β β')

/-- **One marked line**: two detections, one by each system, each on one transition; with the total `a²` on
the records of two transitions outside the reference, the sum over unequal states is, for every two
transitions and from two states on, the registered weight of one marked line. -/
theorem frame_one_records {n : ℕ} (hn : 2 ≤ n) (e : RestEnergy.Turn) (a : ℝ)
    (w : RestEnergy.Turn × RestEnergy.Turn × Fin n × Fin n → ℝ)
    (hα : ∀ β y z, Detection.KeptByExchanges fun α => w (α, β, y, z))
    (hβ : ∀ α y z, Detection.KeptByExchanges fun β => w (α, β, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin n)) α β y z, w (α, β, σ y, σ' z) = w (α, β, y, z))
    (htot : ∑ α ∈ outside e, ∑ β ∈ outside e, ∑ y, ∑ z, w (α, β, y, z) = a ^ 2)
    (α β : RestEnergy.Turn) :
    ∑ y, ∑ z, (if y = z then 0 else w (α, β, y, z)) =
      EndpointWeights.registeredWeight (EndpointWeights.share 1) n (TwoDetectors.frameTest 1 n) a 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  obtain ⟨c, hc⟩ : ∃ c, ∀ r, w r = c :=
    ⟨w (α, β, ⟨0, by omega⟩, ⟨0, by omega⟩), fun r => pair_records_const w hα hβ hσ r _⟩
  rw [sum_unequal]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card_outside,
    Nat.cast_ofNat] at htot ⊢
  have h2 : (296 * 296 : ℝ) * (n * (n * c)) = a ^ 2 := by
    rw [← htot]
    ring
  rw [EndpointWeights.registeredWeight, TwoDetectors.frameTest_one n hn1,
    EndpointWeights.trace_minus_uniform hn0, compl_of_total hn0 (296 * 296) c a h2, share_one]
  ring

/-- **One marked line with one state**: the sum over unequal states is `0`, while the registered weight is
`(1/296)² a²`, which is `0` only for `a = 0`. -/
theorem frame_one_one_state (a : ℝ) (w : RestEnergy.Turn × RestEnergy.Turn × Fin 1 × Fin 1 → ℝ)
    (α β : RestEnergy.Turn) :
    ∑ y, ∑ z, (if y = z then 0 else w (α, β, y, z)) = 0 ∧
      EndpointWeights.registeredWeight (EndpointWeights.share 1) 1 (TwoDetectors.frameTest 1 1) a 1 =
        (1 / 296) ^ 2 * a ^ 2 ∧
      (EndpointWeights.registeredWeight (EndpointWeights.share 1) 1 (TwoDetectors.frameTest 1 1) a 1 = 0 ↔
        a = 0) := by
  have hr : EndpointWeights.registeredWeight (EndpointWeights.share 1) 1 (TwoDetectors.frameTest 1 1) a 1 =
      (1 / 296) ^ 2 * a ^ 2 := by
    rw [EndpointWeights.registeredWeight, frameTest_one_one, Matrix.one_mul, Matrix.trace_kronecker,
      share_one]
    simp only [EndpointWeights.uniformEnd, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_one, smul_eq_mul]
    ring
  refine ⟨by simp, hr, ?_⟩
  rw [hr]
  constructor
  · intro h0
    have h1 : a ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).1 h1
  · rintro rfl
    ring

/-- With no state, both sides of the sums of three, of two and of one marked line are `0`. -/
theorem frames_no_state (e : RestEnergy.Turn) (a : ℝ) (w : RestEnergy.Turn × Fin 0 × Fin 0 → ℝ)
    (v : RestEnergy.Turn × RestEnergy.Turn × Fin 0 × Fin 0 → ℝ) (α β : RestEnergy.Turn) :
    ∑ τ ∈ outside e, ∑ y, w (τ, y, y) =
        EndpointWeights.registeredWeight (EndpointWeights.share 3) 0 (TwoDetectors.frameTest 3 0) a 1 ∧
      ∑ τ ∈ outsideAlong e, ∑ y, w (τ, y, y) =
        EndpointWeights.registeredWeight (EndpointWeights.share 2) 0 (TwoDetectors.frameTest 2 0) a 1 ∧
      ∑ y, ∑ z, (if y = z then 0 else v (α, β, y, z)) =
        EndpointWeights.registeredWeight (EndpointWeights.share 1) 0 (TwoDetectors.frameTest 1 0) a 1 := by
  simp [EndpointWeights.registeredWeight, Matrix.trace]

/-! ## At the solution, and the recurrence -/

/-- **The recurrence factor multiplies the registered weight.** -/
theorem registeredWeight_eq_mul (s : ℝ) (n : ℕ) (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (a c : ℝ) :
    EndpointWeights.registeredWeight s n E a c = EndpointWeights.registeredWeight s n E a 1 * c := by
  rw [EndpointWeights.registeredWeight, EndpointWeights.registeredWeight, mul_one]

/-- **Three marked lines at the solution**: eight states, `a = a(3)`: the sum is `weightThree 1`, and times
the recurrence factor `c` it is `weightThree c`. -/
theorem three_at_solution (e : RestEnergy.Turn) (w : RestEnergy.Turn × Fin 8 × Fin 8 → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin 8)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z))
    (htot : ∑ τ ∈ outside e, ∑ y, ∑ z, w (τ, y, z) = EndpointWeights.retModulus 3 Real.pi ^ 2) :
    ∑ τ ∈ outside e, ∑ y, w (τ, y, y) = EndpointWeights.weightThree 1 ∧
      ∀ c : ℝ, (∑ τ ∈ outside e, ∑ y, w (τ, y, y)) * c = EndpointWeights.weightThree c := by
  have h := (frame_records (by norm_num) e _ w hτ hσ htot).1
  have hw : ∀ c : ℝ, EndpointWeights.weightThree c = EndpointWeights.registeredWeight
      (EndpointWeights.share 3) 8 (TwoDetectors.frameTest 3 8) (EndpointWeights.retModulus 3 Real.pi) c :=
    fun c => (TwoDetectors.weights_frameTest 0 c).2.2.2
  exact ⟨by rw [h, hw], fun c => by rw [h, hw, registeredWeight_eq_mul _ _ _ _ c]⟩

/-- **Two marked lines at the solution**: ten states, `a = a(5)`: the sum is `weightTwo 1`. -/
theorem two_at_solution (e : RestEnergy.Turn) (w : RestEnergy.Turn × Fin 10 × Fin 10 → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin 10)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z))
    (htot : ∑ τ ∈ outside e, ∑ y, ∑ z, w (τ, y, z) = EndpointWeights.retModulus 5 Real.pi ^ 2) :
    ∑ τ ∈ outsideAlong e, ∑ y, w (τ, y, y) = EndpointWeights.weightTwo 1 ∧
      ∀ c : ℝ, (∑ τ ∈ outsideAlong e, ∑ y, w (τ, y, y)) * c = EndpointWeights.weightTwo c := by
  have h := (frame_records (by norm_num) e _ w hτ hσ htot).2
  have hw : ∀ c : ℝ, EndpointWeights.weightTwo c = EndpointWeights.registeredWeight
      (EndpointWeights.share 2) 10 (TwoDetectors.frameTest 2 10) (EndpointWeights.retModulus 5 Real.pi) c :=
    fun c => (TwoDetectors.weights_frameTest 0 c).2.2.1
  exact ⟨by rw [h, hw], fun c => by rw [h, hw, registeredWeight_eq_mul _ _ _ _ c]⟩

/-- **One marked line at the solution**: ten states, `a = a(1)`: the sum is `weightOne 1`. -/
theorem one_at_solution (e : RestEnergy.Turn) (w : RestEnergy.Turn × RestEnergy.Turn × Fin 10 × Fin 10 → ℝ)
    (hα : ∀ β y z, Detection.KeptByExchanges fun α => w (α, β, y, z))
    (hβ : ∀ α y z, Detection.KeptByExchanges fun β => w (α, β, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin 10)) α β y z, w (α, β, σ y, σ' z) = w (α, β, y, z))
    (htot : ∑ α ∈ outside e, ∑ β ∈ outside e, ∑ y, ∑ z, w (α, β, y, z) =
      EndpointWeights.retModulus 1 Real.pi ^ 2) (α β : RestEnergy.Turn) :
    ∑ y, ∑ z, (if y = z then 0 else w (α, β, y, z)) = EndpointWeights.weightOne 1 ∧
      ∀ c : ℝ, (∑ y, ∑ z, (if y = z then 0 else w (α, β, y, z))) * c = EndpointWeights.weightOne c := by
  have h := frame_one_records (by norm_num) e _ w hα hβ hσ htot α β
  have hw : ∀ c : ℝ, EndpointWeights.weightOne c = EndpointWeights.registeredWeight
      (EndpointWeights.share 1) 10 (TwoDetectors.frameTest 1 10) (EndpointWeights.retModulus 1 Real.pi) c :=
    fun c => (TwoDetectors.weights_frameTest 0 c).2.1
  exact ⟨by rw [h, hw], fun c => by rw [h, hw, registeredWeight_eq_mul _ _ _ _ c]⟩

/-- **No marked line at the solution**: one state: the sum is `weightZero a 1`. -/
theorem zero_at_solution (e : RestEnergy.Turn) (a : ℝ) (w : RestEnergy.Turn × Fin 1 × Fin 1 → ℝ)
    (hτ : ∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z))
    (hσ : ∀ (σ σ' : Equiv.Perm (Fin 1)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z))
    (htot : ∑ τ ∈ outside e, ∑ y, ∑ z, w (τ, y, z) = a ^ 2) :
    ∑ τ ∈ outside e, w (τ, 0, 0) = EndpointWeights.weightZero a 1 ∧
      ∀ c : ℝ, (∑ τ ∈ outside e, w (τ, 0, 0)) * c = EndpointWeights.weightZero a c := by
  have h := frame_zero_records e a w hτ hσ htot
  have hw : ∀ c : ℝ, EndpointWeights.weightZero a c = EndpointWeights.registeredWeight
      (EndpointWeights.share 0) 1 (TwoDetectors.frameTest 0 1) a c :=
    fun c => (TwoDetectors.weights_frameTest a c).1
  exact ⟨by rw [h, hw], fun c => by rw [h, hw, registeredWeight_eq_mul _ _ _ _ c]⟩

/-! ## The number of states of the meeting -/

theorem card_vtx_zero : (Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 0).card = 1 := by
  decide +kernel

theorem card_vtx_two : (Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card = 10 := by
  decide +kernel

theorem card_vtx_three : (Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 3).card = 0 := by
  decide +kernel

/-- **The number of states of the meeting**: the joint outcomes with as many lines as the lines on which the
two systems meet number `1, 10, 10, 0`. The first two are the numbers of states of the weights of no and of
one marked line; the third is the `n₂ = 10` of every solution of the two equalities; no joint outcome has
three lines, and there the number of states `8` is that of the solution alone. -/
theorem meeting_counts (h k : Fin 5) (hk : h ≠ k) :
    ((Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 0).card).card = 1 ∧
      (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 1).card).card = 10 ∧
      (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 2).card).card = 10 ∧
      (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 3).card).card = 0) ∧
    (∀ n : ℕ, n = (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 1).card).card →
      ∀ c : ℝ, EndpointWeights.weightOne c = EndpointWeights.registeredWeight (EndpointWeights.share 1) n
        (TwoDetectors.frameTest 1 n) (EndpointWeights.retModulus 1 Real.pi) c) ∧
    (∀ n : ℕ, n = (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 0).card).card →
      ∀ a c : ℝ, EndpointWeights.weightZero a c = EndpointWeights.registeredWeight (EndpointWeights.share 0) n
        (TwoDetectors.frameTest 0 n) a c) ∧
    (∀ (δ : ℝ) (m2 n2 m3 n3 : ℕ), m2 ∈ Finset.Icc 2 5 → n2 ∈ Finset.Icc 1 16 → m3 ∈ Finset.Icc 2 5 →
      n3 ∈ Finset.Icc 1 16 → EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ) →
      EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ) →
      n2 = (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 2).card).card ∧ n3 = 8) := by
  obtain ⟨c0, c1, c2, c3⟩ := EndpointWeights.card_markedLines h k hk
  rw [c0, c1, c2, c3, card_vtx_zero, card_vtx_two, card_vtx_three]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro n rfl c
    exact (TwoDetectors.weights_frameTest 0 c).2.1
  · rintro n rfl a c
    exact (TwoDetectors.weights_frameTest a c).1
  · intro δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
    obtain ⟨-, h52, h38⟩ := EndpointWeights.joint_solution δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
    simp only [Prod.mk.injEq] at h52 h38
    exact ⟨h52.2, h38.2⟩

/-! ## The strength from the weight -/

/-- **The strength from the weight, one rule for the four**: where the sign `(-1)^{|S_d|}` is `1`
(`d = 0, 1, 2`) the strength is the registered weight, where it is `-1` (`d = 3`) the strength is the square
root of the registered weight. -/
theorem strengths_from_weights (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (m : Problem.Graph.Flag → ℝ)
    (hY : ∀ x : Problem.Graph.Flag, x.1 = Problem.Graph.vEmpty → m x = 1 / 5)
    (hE : ∀ x : Problem.Graph.Flag, x.1 ≠ Problem.Graph.vEmpty →
      m x = (1 / 4) * ∑ y, (Problem.Graph.B x y : ℝ) * m y) :
    ((-1 : ℤ) ^ (EndpointWeights.markedLines h k 0).card = 1 ∧
        Strengths.strengthZero =
          EndpointWeights.weightZero (Real.exp (Recurrence.meanLogTransmission h m)) 1) ∧
      ((-1 : ℤ) ^ (EndpointWeights.markedLines h k 1).card = 1 ∧
        Strengths.strengthOne = EndpointWeights.weightOne Strengths.stepNorm) ∧
      ((-1 : ℤ) ^ (EndpointWeights.markedLines h k 2).card = 1 ∧
        Strengths.strengthTwo e = EndpointWeights.weightTwo
          ((Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0)) ∧
      ((-1 : ℤ) ^ (EndpointWeights.markedLines h k 3).card = -1 ∧
        Strengths.strengthThree = Real.sqrt (EndpointWeights.weightThree 1)) := by
  obtain ⟨g0, g1, g2, -⟩ := RegisteredStrengths.strengths_registered e h m hY hE
  have hs := EndpointWeights.sign_markedLines h k hk
  simp only [Prod.mk.injEq] at hs
  exact ⟨⟨hs.1, g0.symm⟩, ⟨hs.2.1, g1.symm⟩, ⟨hs.2.2.1, g2.symm⟩,
    ⟨hs.2.2.2, RegisteredStrengths.strengthThree_eq_sqrt⟩⟩

/-! ## One statement -/

/-- **The probability of a detection, on records**: a weight on the records of a detection that the exchanges
of the walk and the renamings of each end keep is uniform and gives each event its number of records over the
number of all; on the transitions outside the reference of a turn the events of the four frames have the
registered weights; and the numbers of joint outcomes with as many lines as the two systems meet on are
`1, 10, 10, 0`, tied to the numbers of states of the weights. -/
theorem detection_on_records (e : RestEnergy.Turn) (h k : Fin 5) (hk : h ≠ k) :
    (∀ (n : ℕ) (w : RestEnergy.Turn × Fin n × Fin n → ℝ),
        (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin n)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
        (∀ r r', w r = w r') ∧
          ∀ (T R : Finset RestEnergy.Turn) (P : Finset (Fin n × Fin n)), T ⊆ R →
            ∑ τ ∈ T, ∑ p ∈ P, w (τ, p.1, p.2) =
              (T.card : ℝ) / R.card * ((P.card : ℝ) / (n : ℝ) ^ 2) * ∑ τ ∈ R, ∑ y, ∑ z, w (τ, y, z)) ∧
    (∀ (n : ℕ) (a : ℝ) (w : RestEnergy.Turn × Fin n × Fin n → ℝ), n ≠ 0 →
        (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin n)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
        ∑ τ ∈ outside e, ∑ y, ∑ z, w (τ, y, z) = a ^ 2 →
        ∑ τ ∈ outside e, ∑ y, w (τ, y, y) =
            EndpointWeights.registeredWeight (EndpointWeights.share 3) n (TwoDetectors.frameTest 3 n) a 1 ∧
          ∑ τ ∈ outsideAlong e, ∑ y, w (τ, y, y) =
            EndpointWeights.registeredWeight (EndpointWeights.share 2) n (TwoDetectors.frameTest 2 n) a 1) ∧
    (∀ (a : ℝ) (w : RestEnergy.Turn × Fin 1 × Fin 1 → ℝ),
        (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin 1)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
        ∑ τ ∈ outside e, ∑ y, ∑ z, w (τ, y, z) = a ^ 2 →
        ∑ τ ∈ outside e, w (τ, 0, 0) =
          EndpointWeights.registeredWeight (EndpointWeights.share 0) 1 (TwoDetectors.frameTest 0 1) a 1) ∧
    (∀ (n : ℕ) (a : ℝ) (w : RestEnergy.Turn × RestEnergy.Turn × Fin n × Fin n → ℝ), 2 ≤ n →
        (∀ β y z, Detection.KeptByExchanges fun α => w (α, β, y, z)) →
        (∀ α y z, Detection.KeptByExchanges fun β => w (α, β, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin n)) α β y z, w (α, β, σ y, σ' z) = w (α, β, y, z)) →
        ∑ α ∈ outside e, ∑ β ∈ outside e, ∑ y, ∑ z, w (α, β, y, z) = a ^ 2 →
        ∀ α β : RestEnergy.Turn, ∑ y, ∑ z, (if y = z then 0 else w (α, β, y, z)) =
          EndpointWeights.registeredWeight (EndpointWeights.share 1) n (TwoDetectors.frameTest 1 n) a 1) ∧
    (((Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 0).card).card = 1 ∧
      (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 1).card).card = 10 ∧
      (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 2).card).card = 10 ∧
      (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 3).card).card = 0) ∧
    (∀ n : ℕ, n = (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 1).card).card →
      ∀ c : ℝ, EndpointWeights.weightOne c = EndpointWeights.registeredWeight (EndpointWeights.share 1) n
        (TwoDetectors.frameTest 1 n) (EndpointWeights.retModulus 1 Real.pi) c) ∧
    (∀ n : ℕ, n = (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 0).card).card →
      ∀ a c : ℝ, EndpointWeights.weightZero a c = EndpointWeights.registeredWeight (EndpointWeights.share 0) n
        (TwoDetectors.frameTest 0 n) a c) ∧
    (∀ (δ : ℝ) (m2 n2 m3 n3 : ℕ), m2 ∈ Finset.Icc 2 5 → n2 ∈ Finset.Icc 1 16 → m3 ∈ Finset.Icc 2 5 →
      n3 ∈ Finset.Icc 1 16 → EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ) →
      EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ) →
      n2 = (Finset.univ.filter fun x : Problem.Graph.Vtx =>
          x.1.card = (EndpointWeights.markedLines h k 2).card).card ∧ n3 = 8)) :=
  ⟨fun _ w hτ hσ => ⟨records_const w hτ hσ, fun T R P hTR => sum_records w hτ hσ T R hTR P⟩,
    fun _ a w hn hτ hσ htot => frame_records hn e a w hτ hσ htot,
    fun a w hτ hσ htot => frame_zero_records e a w hτ hσ htot,
    fun _ a w hn hα hβ hσ htot α β => frame_one_records hn e a w hα hβ hσ htot α β,
    meeting_counts h k hk⟩

end

end ClosedDescription.DetectionRecords
