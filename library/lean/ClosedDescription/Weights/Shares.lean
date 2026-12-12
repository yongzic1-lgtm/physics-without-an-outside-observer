import Mathlib
import Problem.FirstSteps
import ClosedDescription.Equations.Kernel
import ClosedDescription.Equations.OneDenominator
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Strength.MarkedOpenResponse
import ClosedDescription.Strength.RootMotions
import ClosedDescription.Ends.EndpointWeights

/-!
# The share of a mark as one equation

On the first returns of the kept turns of a line out (`RootMotions.keptC h`: unit sums of rows and of columns, a
simple unit root with uniform vectors) the closed walks, a step weighing `z`, in which one visit of each type that a
record marks is marked, have at `z = 1` a pole whose order is the number of the types; its leading coefficient is
the product over the types of the number of the turns of the type over the number of the kept turns. The four marks
of a turn register no type; two types of one turn each, the turns of the two ends; the turns along the line out;
all the kept turns. Their shares `1`, `1/M²`, `M_h/M`, `1` are the values of this one equation. No definition holds
a number of the result; the numbers are the values of theorems.

* The residue. Unknown: the leading term of `(1 - z T)⁻¹` at a simple root at `z = 1`. Equation: the residue of
  `OneDenominator.tendsto_residue`, the derivative of the kernel between the two vectors being `-1`. Solution:
  `(1 - z) (1 - z T)⁻¹ → r l` (`tendsto_resolvent`).
* The marked closed walks. Unknown: the closed walks with one marked visit, and with one visit of each of two marked
  types. Equation: `Tr[(1 - zT)⁻¹ zTD]` and `Tr[(1 - zT)⁻¹ zTD (1 - zT)⁻¹ zTD']` (`loopsOne`, `loopsTwo`); where
  the series of the powers converges, the closed walks of `m + 1` steps whose last visit is marked
  (`loopsOne_eq_tsum`). Solution: a pole of order one with the coefficient `l ⬝ᵥ T D r`, of order two with
  `(l ⬝ᵥ T D r)(l ⬝ᵥ T D' r)` (`tendsto_loopsOne`, `tendsto_loopsTwo`).
* The share of a set. Unknown: that coefficient for the mark of the visits to a set `A` (`mark`). Equation: unit
  column sums, `r = 1/n`, `l = 1`. Solution: `|A|/n` (`share_of_set`); for one and for two types the product over
  the types (`shareOf`, `shareOf_one`, `shareOf_two`), on the kept turns (`kept_shareOf_one`, `kept_shareOf_two`).
* The types of a mark. Unknown: the kept turns that a mark leaves unchanged, and the types that its record
  registers. Equation: the kept turns in `EndpointWeights.unchangedTurns` (`unchanged`); no type for the mark of no
  line, the unchanged turns when there are any, else the turns of the two ends (`types`). Solution: all the kept
  turns for three lines, those along the line out for two, none for one line and for none (`card_unchanged`,
  `card_unchanged_eq`); `296` and `60` (`card_unchanged_values`); the types of the four marks (`types_values`).
* The shares. Unknown: the share of each mark. Equation: the share of its types (`share`). Solution: `1`, `(1/M)²`,
  `M_h/M`, `1`, in numbers `1`, `(1/296)²`, `60/296`, `1` (`share_values`, `share_values_numbers`); the same for
  every two turns of the ends (`share_two_types`); each the leading coefficient of the pole of its marked closed
  walks (`share_is_pole`).
* The control. On the whole chain of the 320 turns the same equation gives `|A|/320`: the sixty turns along the
  line out have `60/320` there and `60/296` on the kept turns, so the share is a share of the kept turns
  (`whole_chain_share`, `whole_chain_share_values`).

Thing: a finite chain with unit sums and a simple unit root; the first returns of the kept turns of a line out, the four marks of a turn, the turns of the two ends of a return.
Unknown: the leading coefficient of the pole of the marked closed walks, the share of a mark.
Uses: `Kernel` (`kernel`, `series`); `OneDenominator` (`SimpleRoot`, `tendsto_residue`); `RootMotions` (`keptC`, `wholeC`, `simpleRoot_kept`, `simpleRoot_whole`, `keptAlong`, `card_keptAlong`); `EndpointWeights` (`Retained`, `card_retained`, `mem_sourceArrivals`, `IsRecorded`, `unchangedTurns`, `card_unchangedTurns`); `MarkedOpenResponse.retainedAlong`; `RestEnergy` (`Turn`, `card_turn`, `sourceArrivals`); `Problem.FirstSteps` (`K`, `firstSteps`); Mathlib.
Gives: `mark`, `loopsOne`, `loopsTwo`, `shareOf`, `tendsto_resolvent`, `tendsto_loopsOne`, `tendsto_loopsTwo`, `loopsOne_eq_tsum`, `share_of_set`, `shareOf_one`, `shareOf_two`, `kept_shareOf_one`, `kept_shareOf_two`, `unchanged`, `types`, `share`, `card_unchanged`, `card_unchanged_values`, `types_values`, `share_values`, `share_values_numbers`, `typeCards`, `shareReal`, `shareReal_values`, `shareReal_eq`, `share_two_types`, `share_is_pole`, `whole_chain_share`.
-/

namespace ClosedDescription.Shares

open Filter Topology
open scoped Matrix
open ClosedDescription.Kernel (kernel)

noncomputable section

/-! ## The marked closed walks of a finite matrix -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The mark of the visits to a set** `A`: one on the diagonal at the states of `A`, zero elsewhere. -/
def mark (A : Finset ι) : Matrix ι ι ℂ := Matrix.diagonal fun i => if i ∈ A then 1 else 0

/-- **The closed walks with one marked visit**: the closed walks of `T`, a step weighing `z`, in which one visit is
marked by `D`, `Tr[(1 - z T)⁻¹ z T D]`. -/
def loopsOne (T D : Matrix ι ι ℂ) (z : ℂ) : ℂ := ((kernel T z)⁻¹ * (z • T * D)).trace

/-- **The closed walks with one visit of each of two marked types**,
`Tr[(1 - z T)⁻¹ z T D (1 - z T)⁻¹ z T D']`. -/
def loopsTwo (T D D' : Matrix ι ι ℂ) (z : ℂ) : ℂ :=
  ((kernel T z)⁻¹ * (z • T * D) * ((kernel T z)⁻¹ * (z • T * D'))).trace

omit [DecidableEq ι] in
/-- **The share of the types that a record marks**: the product over the types of the number of the states of the
type over the number of all the states. -/
def shareOf (types : List (Finset ι)) : ℂ := (types.map fun A => (A.card : ℂ) / Fintype.card ι).prod

omit [DecidableEq ι] in
theorem shareOf_nil : shareOf ([] : List (Finset ι)) = 1 := by
  simp only [shareOf, List.map_nil, List.prod_nil]

omit [DecidableEq ι] in
theorem shareOf_singleton (A : Finset ι) : shareOf [A] = (A.card : ℂ) / Fintype.card ι := by
  simp only [shareOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

omit [DecidableEq ι] in
theorem shareOf_pair (A A' : Finset ι) :
    shareOf [A, A'] = (A.card : ℂ) / Fintype.card ι * ((A'.card : ℂ) / Fintype.card ι) := by
  simp only [shareOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-! ### The residue at the unit root -/

/-- **The residue at the unit root.** At a simple root at `z = 1` with the right vector `r` and the left vector
`l`, `(1 - z) (1 - z T)⁻¹ → r l` as `z → 1`, `z ≠ 1`: the residue of `OneDenominator.tendsto_residue` is written
with `z - 1` and carries the factor `(l ⬝ᵥ (-T) r)⁻¹ = (-1)⁻¹`. -/
theorem tendsto_resolvent {T : Matrix ι ι ℂ} {r l : ι → ℂ} (h : OneDenominator.SimpleRoot T 1 r l) :
    Tendsto (fun z => (1 - z) • (kernel T z)⁻¹) (𝓝[≠] 1) (𝓝 (Matrix.vecMulVec r l)) := by
  obtain ⟨h1, h2⟩ := OneDenominator.tendsto_residue h
  rw [h2, inv_one] at h1
  have e : -(((-1 : ℂ))⁻¹ • Matrix.vecMulVec r l) = Matrix.vecMulVec r l := by
    norm_num
  have h3 := h1.neg
  rw [e] at h3
  refine h3.congr fun z => ?_
  simp only [← neg_smul, neg_sub]

omit [DecidableEq ι] in
/-- `Tr (r l M) = l ⬝ᵥ M r`. -/
theorem trace_vecMulVec_mul (r l : ι → ℂ) (M : Matrix ι ι ℂ) :
    (Matrix.vecMulVec r l * M).trace = l ⬝ᵥ (M *ᵥ r) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm r, ← Matrix.dotProduct_mulVec]

omit [DecidableEq ι] in
/-- `r l M r l = (l ⬝ᵥ M r) r l`. -/
theorem vecMulVec_mul_mul_vecMulVec (r l : ι → ℂ) (M : Matrix ι ι ℂ) :
    Matrix.vecMulVec r l * M * Matrix.vecMulVec r l = (l ⬝ᵥ (M *ᵥ r)) • Matrix.vecMulVec r l := by
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.dotProduct_mulVec]

omit [DecidableEq ι] in
/-- `Tr (r l M r l M') = (l ⬝ᵥ M r) (l ⬝ᵥ M' r)`. -/
theorem trace_vecMulVec_mul_two (r l : ι → ℂ) (M M' : Matrix ι ι ℂ) :
    (Matrix.vecMulVec r l * M * (Matrix.vecMulVec r l * M')).trace = (l ⬝ᵥ (M *ᵥ r)) * (l ⬝ᵥ (M' *ᵥ r)) := by
  rw [← Matrix.mul_assoc, vecMulVec_mul_mul_vecMulVec, Matrix.smul_mul, Matrix.trace_smul,
    trace_vecMulVec_mul, smul_eq_mul]

omit [DecidableEq ι] in
/-- A marked step `z T E` tends to `T E` as `z → 1`. -/
theorem tendsto_step (T E : Matrix ι ι ℂ) : Tendsto (fun z : ℂ => z • T * E) (𝓝[≠] 1) (𝓝 (T * E)) := by
  have hc : Continuous fun z : ℂ => z • T * E := by fun_prop
  exact (hc.tendsto' 1 (T * E) (by simp)).mono_left nhdsWithin_le_nhds

/-! ### The poles of the marked closed walks -/

/-- **The closed walks with one marked visit have a pole of order one** at a simple root at `z = 1`, with the
coefficient `l ⬝ᵥ T D r`. -/
theorem tendsto_loopsOne {T : Matrix ι ι ℂ} {r l : ι → ℂ} (h : OneDenominator.SimpleRoot T 1 r l)
    (D : Matrix ι ι ℂ) :
    Tendsto (fun z => (1 - z) * loopsOne T D z) (𝓝[≠] 1) (𝓝 (l ⬝ᵥ ((T * D) *ᵥ r))) := by
  have hP := (tendsto_resolvent h).mul (tendsto_step T D)
  have hcont : Continuous fun M : Matrix ι ι ℂ => M.trace := continuous_id.matrix_trace
  have hT := (hcont.tendsto' (Matrix.vecMulVec r l * (T * D)) (l ⬝ᵥ ((T * D) *ᵥ r))
    (trace_vecMulVec_mul r l (T * D))).comp hP
  refine hT.congr fun z => ?_
  simp only [Function.comp_apply, loopsOne, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **The closed walks with one visit of each of two marked types have a pole of order two** at a simple root at
`z = 1`, with the coefficient `(l ⬝ᵥ T D r) (l ⬝ᵥ T D' r)`. -/
theorem tendsto_loopsTwo {T : Matrix ι ι ℂ} {r l : ι → ℂ} (h : OneDenominator.SimpleRoot T 1 r l)
    (D D' : Matrix ι ι ℂ) :
    Tendsto (fun z => (1 - z) ^ 2 * loopsTwo T D D' z) (𝓝[≠] 1)
      (𝓝 ((l ⬝ᵥ ((T * D) *ᵥ r)) * (l ⬝ᵥ ((T * D') *ᵥ r)))) := by
  have hR := tendsto_resolvent h
  have hP := (hR.mul (tendsto_step T D)).mul (hR.mul (tendsto_step T D'))
  have hcont : Continuous fun M : Matrix ι ι ℂ => M.trace := continuous_id.matrix_trace
  have hT := (hcont.tendsto' _ _ (trace_vecMulVec_mul_two r l (T * D) (T * D'))).comp hP
  refine hT.congr fun z => ?_
  simp only [Function.comp_apply, loopsTwo, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- **The meaning of `loopsOne`**: where the series of the powers of `z T` converges (`Kernel.series`), the closed
walks with one marked visit are the sum over `m` of the closed walks of `m + 1` steps whose last visit is
marked. -/
theorem loopsOne_eq_tsum (T D : Matrix ι ι ℂ) (z : ℂ) (S : Matrix ι ι ℂ)
    (hS : HasSum (fun n : ℕ => (z • T) ^ n) S) :
    loopsOne T D z = ∑' m : ℕ, ((z • T) ^ (m + 1) * D).trace := by
  have hK : (kernel T z)⁻¹ = S := Matrix.inv_eq_right_inv (Kernel.series T z S hS).1
  let g : Matrix ι ι ℂ →+ ℂ :=
    { toFun := fun X => (X * (z • T * D)).trace
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.add_mul, Matrix.trace_add] }
  have hg : Continuous g := (continuous_id.matrix_mul continuous_const).matrix_trace
  have h1 := hS.map g hg
  have hfun : (⇑g ∘ fun n : ℕ => (z • T) ^ n) = fun m : ℕ => ((z • T) ^ (m + 1) * D).trace := by
    funext m
    show ((z • T) ^ m * (z • T * D)).trace = ((z • T) ^ (m + 1) * D).trace
    rw [pow_succ, Matrix.mul_assoc]
  rw [hfun] at h1
  rw [h1.tsum_eq, loopsOne, hK]
  rfl

/-! ### The share of a set, for unit column sums -/

/-- **The share of a set.** With unit column sums, `r = 1/n` and `l = 1`, the coefficient of the mark of the
visits to `A` is the number of the states of `A` over the number `n` of all the states. -/
theorem share_of_set {T : Matrix ι ι ℂ} (hcol : ∀ j, ∑ i, T i j = 1) (A : Finset ι) :
    (fun _ => (1 : ℂ)) ⬝ᵥ ((T * mark A) *ᵥ fun _ => (Fintype.card ι : ℂ)⁻¹) =
      (A.card : ℂ) / Fintype.card ι := by
  have hv : (fun _ => (1 : ℂ)) ᵥ* T = fun _ => 1 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, one_mul]
    exact hcol j
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, hv]
  simp only [mark, dotProduct, Matrix.vecMul_diagonal, one_mul, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- With the left vector `1` of the root `1` the columns of `T` add up to one. -/
theorem colSum_of_simpleRoot {T : Matrix ι ι ℂ} {r : ι → ℂ} (h : OneDenominator.SimpleRoot T 1 r fun _ => 1)
    (j : ι) : ∑ i, T i j = 1 := by
  have h1 := congrFun h.left j
  simp only [Matrix.vecMul, dotProduct, one_mul, Pi.smul_apply, smul_eq_mul] at h1
  exact h1

/-- **One type**: at a simple unit root with `r = 1/n` and `l = 1` (so that the columns add up to one), the
leading coefficient of the closed walks with one marked visit to `A` is the share of `[A]`. -/
theorem shareOf_one {T : Matrix ι ι ℂ}
    (h : OneDenominator.SimpleRoot T 1 (fun _ => (Fintype.card ι : ℂ)⁻¹) fun _ => 1) (A : Finset ι) :
    Tendsto (fun z => (1 - z) * loopsOne T (mark A) z) (𝓝[≠] 1) (𝓝 (shareOf [A])) := by
  have h1 := tendsto_loopsOne h (mark A)
  rwa [share_of_set (colSum_of_simpleRoot h), ← shareOf_singleton] at h1

/-- **Two types**: the leading coefficient of the closed walks with one visit to `A` and one visit to `A'` marked
is the share of `[A, A']`, the product of the two shares. -/
theorem shareOf_two {T : Matrix ι ι ℂ}
    (h : OneDenominator.SimpleRoot T 1 (fun _ => (Fintype.card ι : ℂ)⁻¹) fun _ => 1) (A A' : Finset ι) :
    Tendsto (fun z => (1 - z) ^ 2 * loopsTwo T (mark A) (mark A') z) (𝓝[≠] 1) (𝓝 (shareOf [A, A'])) := by
  have h1 := tendsto_loopsTwo h (mark A) (mark A')
  rwa [share_of_set (colSum_of_simpleRoot h), share_of_set (colSum_of_simpleRoot h), ← shareOf_pair] at h1

end General

/-! ## The kept turns of a line out -/

section Kept

/-- The simple unit root of the first returns of the kept turns, with the right vector one over the number of the
kept turns (`RootMotions.simpleRoot_kept`, `EndpointWeights.card_retained`). -/
theorem simpleRoot_kept_card (h : Fin 5) :
    OneDenominator.SimpleRoot (RootMotions.keptC h) 1
      (fun _ => (Fintype.card (EndpointWeights.Retained h) : ℂ)⁻¹) fun _ => 1 := by
  have e : (Fintype.card (EndpointWeights.Retained h) : ℂ) = 296 := by
    rw [EndpointWeights.card_retained]
    norm_num
  rw [e]
  exact RootMotions.simpleRoot_kept h

/-- **One type on the kept turns.** -/
theorem kept_shareOf_one (h : Fin 5) (A : Finset (EndpointWeights.Retained h)) :
    Tendsto (fun z => (1 - z) * loopsOne (RootMotions.keptC h) (mark A) z) (𝓝[≠] 1) (𝓝 (shareOf [A])) :=
  shareOf_one (simpleRoot_kept_card h) A

/-- **Two types on the kept turns.** -/
theorem kept_shareOf_two (h : Fin 5) (A A' : Finset (EndpointWeights.Retained h)) :
    Tendsto (fun z => (1 - z) ^ 2 * loopsTwo (RootMotions.keptC h) (mark A) (mark A') z) (𝓝[≠] 1)
      (𝓝 (shareOf [A, A'])) :=
  shareOf_two (simpleRoot_kept_card h) A A'

/-- An arrival that is not recorded is a flag of the first steps. -/
theorem mem_K_of_not_recorded (h : Fin 5) (x : Problem.Graph.Flag) (hx : x ∉ RestEnergy.sourceArrivals h) :
    x ∈ Problem.FirstSteps.K h := by
  rw [EndpointWeights.mem_sourceArrivals, EndpointWeights.IsRecorded, not_or] at hx
  rw [Problem.FirstSteps.K, Finset.mem_filter]
  exact ⟨Finset.mem_univ x, hx⟩

/-- A flag of the first steps is not recorded. -/
theorem not_recorded_of_mem_K (h : Fin 5) (x : Problem.Graph.Flag) (hx : x ∈ Problem.FirstSteps.K h) :
    x ∉ RestEnergy.sourceArrivals h := by
  rw [Problem.FirstSteps.K, Finset.mem_filter] at hx
  rw [EndpointWeights.mem_sourceArrivals, EndpointWeights.IsRecorded, not_or]
  exact hx.2

/-- **Every kept turn is a first step of its line out**: it starts at an arrival that is not recorded. -/
theorem mem_firstSteps (h : Fin 5) (α : EndpointWeights.Retained h) :
    α.1.1 ∈ Problem.FirstSteps.firstSteps h := by
  rw [Problem.FirstSteps.firstSteps, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨mem_K_of_not_recorded h _ α.2, Finset.mem_univ _⟩, α.1.2⟩

/-- **The kept turns that a mark leaves unchanged**: the kept turns of the line out `h` that lie in
`EndpointWeights.unchangedTurns h d`, the turns along whose departure every generator of the mark `d` keeps the
reading. -/
def unchanged (h : Fin 5) (d : Fin 4) : Finset (EndpointWeights.Retained h) :=
  Finset.univ.filter fun α => α.1.1 ∈ EndpointWeights.unchangedTurns h d

/-- **The types that a record of the mark registers**: none when the mark has no line; the kept turns that the
mark leaves unchanged when there are any; otherwise the turns `a` and `b` of the two ends, a type each. -/
def types (h : Fin 5) (d : Fin 4) (a b : EndpointWeights.Retained h) :
    List (Finset (EndpointWeights.Retained h)) :=
  if d = 0 then [] else if (unchanged h d).Nonempty then [unchanged h d] else [{a}, {b}]

/-- **The share of the mark** `d`: the share of the types that its record registers. -/
def share (h : Fin 5) (d : Fin 4) (a b : EndpointWeights.Retained h) : ℂ := shareOf (types h d a b)

theorem mem_unchanged (h : Fin 5) (d : Fin 4) (α : EndpointWeights.Retained h) :
    α ∈ unchanged h d ↔ d = 3 ∨ (d = 2 ∧ α.1.1.2 = h) := by
  simp only [unchanged, EndpointWeights.unchangedTurns, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_iff_right (mem_firstSteps h α)

set_option maxRecDepth 20000 in
/-- The mark of three lines leaves every kept turn unchanged. -/
theorem unchanged_three (h : Fin 5) : unchanged h 3 = Finset.univ := by
  ext α
  simp [mem_unchanged]

set_option maxRecDepth 20000 in
/-- The mark of two lines leaves the kept turns along the line out unchanged. -/
theorem unchanged_two (h : Fin 5) :
    unchanged h 2 = Finset.univ.filter fun α : EndpointWeights.Retained h => α.1.1.2 = h := by
  ext α
  simp [mem_unchanged, show (2 : Fin 4) ≠ 3 by decide]

set_option maxRecDepth 20000 in
/-- The mark of one line leaves no kept turn unchanged. -/
theorem unchanged_one (h : Fin 5) : unchanged h 1 = ∅ := by
  ext α
  simp [mem_unchanged, show (1 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 2 by decide]

set_option maxRecDepth 20000 in
/-- The mark of no line leaves no kept turn unchanged. -/
theorem unchanged_zero (h : Fin 5) : unchanged h 0 = ∅ := by
  ext α
  simp [mem_unchanged, show (0 : Fin 4) ≠ 3 by decide, show (0 : Fin 4) ≠ 2 by decide]

/-- A kept turn as a first step: its arrival and its line out. -/
def asStep (h : Fin 5) : EndpointWeights.Retained h ↪ Problem.Graph.Flag × Fin 5 :=
  ⟨fun α => α.1.1, fun _ _ e => Subtype.ext (Subtype.ext e)⟩

set_option maxRecDepth 20000 in
/-- **The unchanged kept turns are the turns of `EndpointWeights.unchangedTurns`.** -/
theorem map_unchanged (h : Fin 5) (d : Fin 4) :
    (unchanged h d).map (asStep h) = EndpointWeights.unchangedTurns h d := by
  ext q
  rw [Finset.mem_map]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have h1 := (mem_unchanged h d α).1 hα
    simp only [EndpointWeights.unchangedTurns, Finset.mem_filter]
    exact ⟨mem_firstSteps h α, h1⟩
  · intro hq
    simp only [EndpointWeights.unchangedTurns, Finset.mem_filter, Problem.FirstSteps.firstSteps,
      Finset.mem_product, Finset.mem_univ, and_true] at hq
    exact ⟨⟨⟨q, hq.1.2⟩, not_recorded_of_mem_K h q.1 hq.1.1⟩, (mem_unchanged h d _).2 hq.2, rfl⟩

theorem card_unchanged_eq (h : Fin 5) (d : Fin 4) :
    (unchanged h d).card = (EndpointWeights.unchangedTurns h d).card := by
  rw [← map_unchanged h d, Finset.card_map]

set_option maxRecDepth 20000 in
/-- **The counts of the unchanged kept turns**: all the kept turns for three lines, the kept turns that leave along
`h` for two, none for one line and for none. -/
theorem card_unchanged (h : Fin 5) :
    (unchanged h 3).card = Fintype.card (EndpointWeights.Retained h) ∧
      (unchanged h 2).card = (Finset.univ.filter fun α : EndpointWeights.Retained h => α.1.1.2 = h).card ∧
      (unchanged h 1).card = 0 ∧ (unchanged h 0).card = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unchanged_three, Finset.card_univ]
  · rw [unchanged_two]
  · rw [unchanged_one, Finset.card_empty]
  · rw [unchanged_zero, Finset.card_empty]

/-- **`296` and `60`** (`EndpointWeights.card_unchangedTurns`, `EndpointWeights.card_retained`). -/
theorem card_unchanged_values (h : Fin 5) :
    (unchanged h 3).card = 296 ∧ (unchanged h 2).card = 60 ∧ Fintype.card (EndpointWeights.Retained h) = 296 := by
  obtain ⟨c3, c2, -, -⟩ := EndpointWeights.card_unchangedTurns h
  exact ⟨(card_unchanged_eq h 3).trans c3, (card_unchanged_eq h 2).trans c2, EndpointWeights.card_retained h⟩

set_option maxRecDepth 20000 in
/-- The sixty kept turns along the line out, read as turns of the whole chain, are `RootMotions.keptAlong h`. -/
theorem keptAlong_eq_unchanged (h : Fin 5) :
    RootMotions.keptAlong h = (unchanged h 2).map (Function.Embedding.subtype _) := by
  rw [unchanged_two]
  unfold RootMotions.keptAlong MarkedOpenResponse.retainedAlong
  rfl

theorem unchanged_two_nonempty (h : Fin 5) : (unchanged h 2).Nonempty := by
  rw [← Finset.card_pos, (card_unchanged_values h).2.1]
  norm_num

set_option maxRecDepth 20000 in
theorem unchanged_three_nonempty (h : Fin 5) : (unchanged h 3).Nonempty := by
  rw [unchanged_three]
  exact Finset.univ_nonempty

theorem types_zero (h : Fin 5) (a b : EndpointWeights.Retained h) : types h 0 a b = [] := by
  unfold types
  exact ite_eq_left rfl

theorem types_of_nonempty (h : Fin 5) (d : Fin 4) (hd : d ≠ 0) (hne : (unchanged h d).Nonempty)
    (a b : EndpointWeights.Retained h) : types h d a b = [unchanged h d] := by
  unfold types
  rw [ite_eq_right hd, ite_eq_left hne]

theorem types_of_empty (h : Fin 5) (d : Fin 4) (hd : d ≠ 0) (hne : ¬(unchanged h d).Nonempty)
    (a b : EndpointWeights.Retained h) : types h d a b = [{a}, {b}] := by
  unfold types
  rw [ite_eq_right hd, ite_eq_right hne]

/-- **The types of the four marks**: none for no line; the turns of the two ends, a type each, for one line; the
kept turns along the line out for two lines; all the kept turns for three lines. -/
theorem types_values (h : Fin 5) (a b : EndpointWeights.Retained h) :
    types h 0 a b = [] ∧ types h 1 a b = [{a}, {b}] ∧
      types h 2 a b = [Finset.univ.filter fun α : EndpointWeights.Retained h => α.1.1.2 = h] ∧
      types h 3 a b = [Finset.univ] := by
  refine ⟨types_zero h a b, ?_, ?_, ?_⟩
  · exact types_of_empty h 1 (by decide) (by rw [unchanged_one]; exact Finset.not_nonempty_empty) a b
  · rw [types_of_nonempty h 2 (by decide) (unchanged_two_nonempty h), unchanged_two]
  · rw [types_of_nonempty h 3 (by decide) (unchanged_three_nonempty h), unchanged_three]

set_option maxRecDepth 20000 in
/-- **The four shares**: `1` for no line; `(1/M)²` for one line, the two ends a type each; `M_h/M` for two lines,
`M_h` the kept turns along the line out; `1` for three lines; `M` the number of the kept turns. -/
theorem share_values (h : Fin 5) (a b : EndpointWeights.Retained h) :
    share h 0 a b = 1 ∧
      share h 1 a b = (1 / (Fintype.card (EndpointWeights.Retained h) : ℂ)) ^ 2 ∧
      share h 2 a b = ((unchanged h 2).card : ℂ) / Fintype.card (EndpointWeights.Retained h) ∧
      share h 3 a b = 1 := by
  have hM : (Fintype.card (EndpointWeights.Retained h) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold share
    rw [types_zero]
    exact shareOf_nil
  · unfold share
    rw [types_of_empty h 1 (by decide) (by rw [unchanged_one]; exact Finset.not_nonempty_empty), shareOf_pair,
      Finset.card_singleton, Finset.card_singleton, Nat.cast_one]
    ring
  · unfold share
    rw [types_of_nonempty h 2 (by decide) (unchanged_two_nonempty h), shareOf_singleton]
  · unfold share
    rw [types_of_nonempty h 3 (by decide) (unchanged_three_nonempty h), shareOf_singleton, unchanged_three,
      Finset.card_univ, div_self hM]

/-- **The four shares in numbers**: `1`, `(1/296)²`, `60/296`, `1`. -/
theorem share_values_numbers (h : Fin 5) (a b : EndpointWeights.Retained h) :
    share h 0 a b = 1 ∧ share h 1 a b = (1 / 296) ^ 2 ∧ share h 2 a b = 60 / 296 ∧ share h 3 a b = 1 := by
  obtain ⟨s0, s1, s2, s3⟩ := share_values h a b
  obtain ⟨-, c2, cM⟩ := card_unchanged_values h
  refine ⟨s0, ?_, ?_, s3⟩
  · rw [s1, cM]
    norm_num
  · rw [s2, c2, cM]
    norm_num

/-- **The numbers of the turns of the types** that a record of the mark registers: none when the mark has no
line; the number of the kept turns that the mark leaves unchanged when there are any; otherwise one turn at
each of the two ends. -/
def typeCards (h : Fin 5) (d : Fin 4) : List ℕ :=
  if d = 0 then [] else if (unchanged h d).Nonempty then [(unchanged h d).card] else [1, 1]

/-- **The share of the mark** `d`, as a real number: the product over its types of the number of the turns
of the type over the number of the kept turns. -/
def shareReal (h : Fin 5) (d : Fin 4) : ℝ :=
  ((typeCards h d).map fun c => (c : ℝ) / Fintype.card (EndpointWeights.Retained h)).prod

set_option maxRecDepth 20000 in
/-- **The four shares as real numbers**: `1`, `(1/296)²`, `60/296`, `1` (`card_unchanged_values`, the numbers of
the unchanged kept turns and of all the kept turns). -/
theorem shareReal_values (h : Fin 5) :
    shareReal h 0 = 1 ∧ shareReal h 1 = (1 / 296) ^ 2 ∧ shareReal h 2 = 60 / 296 ∧ shareReal h 3 = 1 := by
  obtain ⟨c3, c2, cM⟩ := card_unchanged_values h
  have h0 : (0 : Fin 4) = 0 := rfl
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  have e1 : ¬(unchanged h 1).Nonempty := by
    rw [unchanged_one]
    exact Finset.not_nonempty_empty
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold shareReal typeCards
    rw [ite_eq_left h0]
    norm_num
  · unfold shareReal typeCards
    rw [ite_eq_right h1, ite_eq_right e1, cM]
    norm_num
  · unfold shareReal typeCards
    rw [ite_eq_right h2, ite_eq_left (unchanged_two_nonempty h), c2, cM]
    norm_num
  · unfold shareReal typeCards
    rw [ite_eq_right h3, ite_eq_left (unchanged_three_nonempty h), c3, cM]
    norm_num

/-- **The share as a real number is the share of the types** that the record of the mark registers, for every two
turns `a`, `b` of the ends (`shareReal_values`, `share_values_numbers`). -/
theorem shareReal_eq (h : Fin 5) (d : Fin 4) (a b : EndpointWeights.Retained h) :
    ((shareReal h d : ℝ) : ℂ) = share h d a b := by
  obtain ⟨s0, s1, s2, s3⟩ := share_values_numbers h a b
  obtain ⟨r0, r1, r2, r3⟩ := shareReal_values h
  have e0 : ((shareReal h 0 : ℝ) : ℂ) = share h 0 a b := by
    rw [r0, s0]
    norm_num
  have e1 : ((shareReal h 1 : ℝ) : ℂ) = share h 1 a b := by
    rw [r1, s1]
    norm_num
  have e2 : ((shareReal h 2 : ℝ) : ℂ) = share h 2 a b := by
    rw [r2, s2]
    norm_num
  have e3 : ((shareReal h 3 : ℝ) : ℂ) = share h 3 a b := by
    rw [r3, s3]
    norm_num
  fin_cases d
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-- **Two types of one turn each**: the share does not depend on the two turns. -/
theorem share_two_types (h : Fin 5) (a b a' b' : EndpointWeights.Retained h) :
    share h 1 a b = share h 1 a' b' := by
  rw [(share_values h a b).2.1, (share_values h a' b').2.1]

/-- **The share is the leading coefficient of the pole of the marked closed walks** of the first returns of the kept
turns, for every mark: `1` with no type; the limit of `(1 - z)` times the closed walks with one marked visit with
one type; the limit of `(1 - z)²` times the closed walks with one visit of each type marked with two types. -/
theorem share_is_pole (h : Fin 5) (d : Fin 4) (a b : EndpointWeights.Retained h) :
    (types h d a b = [] ∧ share h d a b = 1) ∨
      (∃ A, types h d a b = [A] ∧
        Tendsto (fun z => (1 - z) * loopsOne (RootMotions.keptC h) (mark A) z) (𝓝[≠] 1)
          (𝓝 (share h d a b))) ∨
      (∃ A A', types h d a b = [A, A'] ∧
        Tendsto (fun z => (1 - z) ^ 2 * loopsTwo (RootMotions.keptC h) (mark A) (mark A') z) (𝓝[≠] 1)
          (𝓝 (share h d a b))) := by
  unfold share
  by_cases hd : d = 0
  · left
    subst hd
    rw [types_zero]
    exact ⟨rfl, shareOf_nil⟩
  · by_cases hne : (unchanged h d).Nonempty
    · right
      left
      rw [types_of_nonempty h d hd hne]
      exact ⟨unchanged h d, rfl, kept_shareOf_one h _⟩
    · right
      right
      rw [types_of_empty h d hd hne]
      exact ⟨{a}, {b}, rfl, kept_shareOf_two h _ _⟩

/-! ## The control: the whole chain of the turns -/

/-- The simple unit root of the whole chain, with the right vector one over the number of the turns
(`RootMotions.simpleRoot_whole`, `RestEnergy.card_turn`). -/
theorem simpleRoot_whole_card :
    OneDenominator.SimpleRoot RootMotions.wholeC 1 (fun _ => (Fintype.card RestEnergy.Turn : ℂ)⁻¹)
      fun _ => 1 := by
  have e : (Fintype.card RestEnergy.Turn : ℂ) = 320 := by
    rw [RestEnergy.card_turn]
    norm_num
  rw [e]
  exact RootMotions.simpleRoot_whole

/-- **On the whole chain** the same equation gives the number of the turns of `A` over the number of all the
turns. -/
theorem whole_chain_share (A : Finset RestEnergy.Turn) :
    Tendsto (fun z => (1 - z) * loopsOne RootMotions.wholeC (mark A) z) (𝓝[≠] 1)
      (𝓝 ((A.card : ℂ) / Fintype.card RestEnergy.Turn)) := by
  have h1 := shareOf_one simpleRoot_whole_card A
  rwa [shareOf_singleton] at h1

/-- **The same sixty turns**: `60/320` on the whole chain, `60/296` on the kept turns; the two differ. -/
theorem whole_chain_share_values (h : Fin 5) :
    Tendsto (fun z => (1 - z) * loopsOne RootMotions.wholeC (mark (RootMotions.keptAlong h)) z) (𝓝[≠] 1)
        (𝓝 (60 / 320)) ∧
      Tendsto (fun z => (1 - z) * loopsOne (RootMotions.keptC h) (mark (unchanged h 2)) z) (𝓝[≠] 1)
        (𝓝 (60 / 296)) ∧
      (60 / 320 : ℂ) ≠ 60 / 296 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h1 := whole_chain_share (RootMotions.keptAlong h)
    rwa [RootMotions.card_keptAlong, RestEnergy.card_turn, Nat.cast_ofNat, Nat.cast_ofNat] at h1
  · have h1 := kept_shareOf_one h (unchanged h 2)
    rwa [shareOf_singleton, (card_unchanged_values h).2.1, EndpointWeights.card_retained, Nat.cast_ofNat,
      Nat.cast_ofNat] at h1

end Kept

end

end ClosedDescription.Shares
