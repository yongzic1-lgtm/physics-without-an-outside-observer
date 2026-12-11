import Mathlib
import ClosedDescription.Equations.Kernel
import ClosedDescription.Equations.OneDenominator
import ClosedDescription.Field.DirectedSource
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.Strength.MarkedOpenResponse
import ClosedDescription.Return.Reading

/-!
# The motions of the root on the turns

The walk on the `320` turns (`RestEnergy.turnWalk`) and the traced chain on the `296` kept turns
(`EndpointWeights.traced h`) are rational chains with unit row and column sums and `det N(1) ≠ 0`,
`N(1) = 1 - P + 𝟙𝟙ᵀ/m`. Read in the complex numbers (`wholeC`, `keptC h`) they are instances of the general
chapter `OneDenominator`; the emission of a complete return is an instance of `DirectedSource`.

* The root `z₀ = 1` of `det (1 - z T)` is simple, with `r = 𝟙/m` and `l = 𝟙`: `K(1) + r l` is the image of
  `N(1)` in the complex numbers (`simpleRoot_whole`, `simpleRoot_kept`).
* A phase `e^{-i v c}` on the steps out of a set `A` of turns moves the root at the rate
  `-i z'(0)/z(0) = c |A|/m` (`motion_whole`, `motion_kept`). On the whole figure the sixty kept turns along
  `h` give `60/320` and all the kept turns `296/320`; on the kept turns the sixty give `60/296` and all of
  them `1` (`motion_whole_values`, `motion_kept_values`). The share `60/296` is the ratio of the two motions
  on the whole figure, and at the coefficient `9/250 · x` the motion of the sixty kept turns is the
  registered weight `weightTwo x` (`same_share`, `motion_registered`).
* The response between two ends to the steps out of the sixty kept turns along `h`, over the response of
  the closed end, tends to `c · 60/296` as `z → 1`, for every reading of nonzero total (`sourced_kept`). A
  reading of total zero sees no closed response at any `z`; the ratio is then `0` everywhere and the limit
  holds only for `c = 0` (`sourced_kept_control`).
* On the sixteen joint outcomes, an emission that emits at each joint outcome the phase of a complete return
  gives `(-s) Σ φ = R`, `s = 5 - 4/z - z`, the rest energy, whatever the direction of the emission
  (`emission_total`, `emission_exists`). A source of total zero, as the two ends of a turn with the weights
  `1` and `-1`, gives `0` (`turn_source_total`, `turn_ends_total`). At `z = 1`, where `s = 0`, no balance
  carries the emission of a complete return (`no_balance_at_one`); at `z = 0` every emission balances
  itself and the product is `0` (`emission_total_at_zero`).

Thing: the walk on the 320 turns and the traced chain on the 296 kept turns, read in the complex numbers; a phase on a set of turns; a reading at one end; the emission of a complete return on the sixteen joint outcomes.
Unknown: whether the unit root is simple; its motion under the phase; the limit of the response between two ends over the closed response; the total of the field of the emission.
Uses: `OneDenominator` (`SimpleRoot`, `simpleRoot_unitSums`, `kernel_eq`, `kernel_ker`, `sourced_ratio`, `phase_mark_exp`); `Kernel` (`kernel`); `DirectedSource` (`DirectedBalance`, `emitted`, `pointField`, `exitWeight`, `total_emission`); `RestEnergy` (`Turn`, `Turn.target`, `turnWalk`, `turnWalk_row_sum`, `turnWalk_col_sum`, `card_turn`, `sourceArrivals`, `restEnergyRatio`, `restEnergyRatio_enclosure`); `EndpointWeights` (`Retained`, `card_retained`, `traced`, `traced_row_sum`, `traced_col_sum`, `onesM`, `Qproj`, `Nmat`, `full_N_one`, `traced_N_one`, `weightTwo`, `weightTwo_eq`); `MarkedOpenResponse` (`retainedAlong`, `card_retainedAlong`); `Reading` (`emitted`, `sum_emitted`); `Source.card_nbr`; `Problem.Graph` (`Vtx`, `G`, `degree_eq_five`).
Gives: `wholeC`, `keptC`, `simpleRoot_whole`, `simpleRoot_kept`, `motion_whole`, `motion_whole_values`, `motion_kept`, `motion_kept_values`, `same_share`, `motion_registered`, `sourced_kept`, `sourced_kept_control`, `emission_total`, `emission_exists`, `turn_source_total`.
-/

namespace ClosedDescription.RootMotions

open Filter Topology
open scoped Matrix
open ClosedDescription.Kernel (kernel)

noncomputable section

/-! ## A rational chain read in the complex numbers -/

section Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The rows of a rational chain, read in `ℂ`, add up to one. -/
theorem map_row_sum (P : Matrix ι ι ℚ) (hrow : ∀ i, ∑ j, P i j = 1) (i : ι) :
    ∑ j, P.map (Rat.cast : ℚ → ℂ) i j = 1 := by
  have h := hrow i
  simp only [Matrix.map_apply]
  exact_mod_cast h

omit [DecidableEq ι] in
/-- The columns of a rational chain, read in `ℂ`, add up to one. -/
theorem map_col_sum (P : Matrix ι ι ℚ) (hcol : ∀ j, ∑ i, P i j = 1) (j : ι) :
    ∑ i, P.map (Rat.cast : ℚ → ℂ) i j = 1 := by
  have h := hcol j
  simp only [Matrix.map_apply]
  exact_mod_cast h

/-- `K(1) + 𝟙𝟙ᵀ/m` of a rational chain read in `ℂ` is the image of `N(1) = 1 - (P - Q)`. -/
theorem kernel_add_eq_map (P : Matrix ι ι ℚ) :
    kernel (P.map (Rat.cast : ℚ → ℂ)) 1 +
        Matrix.vecMulVec (fun _ => ((Fintype.card ι : ℕ) : ℂ)⁻¹) (fun _ => (1 : ℂ)) =
      (EndpointWeights.Nmat P 1).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp only [OneDenominator.kernel_eq, EndpointWeights.Nmat, EndpointWeights.Qproj,
    EndpointWeights.onesM, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- `det N(1) ≠ 0` passes to the complex numbers: `K(1) + 𝟙𝟙ᵀ/m` of the chain read in `ℂ` is a unit. -/
theorem isUnit_of_rat (P : Matrix ι ι ℚ) (hN : (EndpointWeights.Nmat P 1).det ≠ 0) :
    IsUnit (kernel (P.map (Rat.cast : ℚ → ℂ)) 1 +
      Matrix.vecMulVec (fun _ => ((Fintype.card ι : ℕ) : ℂ)⁻¹) (fun _ => (1 : ℂ))) := by
  rw [kernel_add_eq_map, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have e : ((EndpointWeights.Nmat P 1).map (Rat.cast : ℚ → ℂ)).det =
      (((EndpointWeights.Nmat P 1).det : ℚ) : ℂ) := by
    have := (RingHom.map_det (Rat.castHom ℂ) (EndpointWeights.Nmat P 1)).symm
    rw [RingHom.mapMatrix_apply] at this
    exact this
  rw [e]
  exact_mod_cast hN

/-- **A rational chain with unit row and column sums and `det N(1) ≠ 0`, read in `ℂ`, has a simple root at
one**, with the right vector `𝟙/m` and the left vector `𝟙`. -/
theorem simpleRoot_of_rat [Nonempty ι] (P : Matrix ι ι ℚ) (hrow : ∀ i, ∑ j, P i j = 1)
    (hcol : ∀ j, ∑ i, P i j = 1) (hN : (EndpointWeights.Nmat P 1).det ≠ 0) :
    OneDenominator.SimpleRoot (P.map (Rat.cast : ℚ → ℂ)) 1 (fun _ => ((Fintype.card ι : ℕ) : ℂ)⁻¹)
      (fun _ => 1) :=
  OneDenominator.simpleRoot_unitSums (T := P.map (Rat.cast : ℚ → ℂ)) (m := Fintype.card ι) rfl
    Fintype.card_pos (map_row_sum P hrow) (map_col_sum P hcol) (isUnit_of_rat P hN)

/-- A root function of the phase `e^{-i v c}` on the steps out of `A`: `zs 0 = 1`, `zs` continuous at `0`,
and `det (1 - zs(v) T diag(e^{-i v c [j ∈ A]})) = 0` for `v` near `0`. -/
def IsRootFunction (T : Matrix ι ι ℂ) (A : Finset ι) (c : ℂ) (zs : ℂ → ℂ) : Prop :=
  zs 0 = 1 ∧ ContinuousAt zs 0 ∧
    ∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T * Matrix.diagonal fun i =>
      Complex.exp (-Complex.I * v * (if i ∈ A then c else 0))) (zs v)).det = 0

/-- For a chain with unit sums and `K(1) + 𝟙𝟙ᵀ/m` a unit, a root function of the phase exists, and every
root function moves at the rate `c |A|/m` (`OneDenominator.phase_mark_exp`). -/
theorem rootFunction_rate {T : Matrix ι ι ℂ} {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1))) (A : Finset ι) (c : ℂ) :
    (∃ zs, IsRootFunction T A c zs) ∧
      ∀ zs, IsRootFunction T A c zs → -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m := by
  obtain ⟨⟨zs, h0, hd, hr, -, -⟩, hall⟩ := OneDenominator.phase_mark_exp hm hm0 hrow hcol hN A c
  exact ⟨⟨zs, h0, hd.continuousAt, hr⟩, fun zs' hz' => hall zs' hz'.1 hz'.2.1 hz'.2.2⟩

end Chain

/-! ## The two matrices of the turns -/

/-- The walk on the `320` turns, read in the complex numbers. -/
def wholeC : Matrix RestEnergy.Turn RestEnergy.Turn ℂ := RestEnergy.turnWalk.map (Rat.cast : ℚ → ℂ)

/-- The traced chain on the `296` kept turns, read in the complex numbers. -/
def keptC (h : Fin 5) : Matrix (EndpointWeights.Retained h) (EndpointWeights.Retained h) ℂ :=
  (EndpointWeights.traced h).map (Rat.cast : ℚ → ℂ)

theorem wholeC_row_sum (i : RestEnergy.Turn) : ∑ j, wholeC i j = 1 :=
  map_row_sum RestEnergy.turnWalk RestEnergy.turnWalk_row_sum i

theorem wholeC_col_sum (j : RestEnergy.Turn) : ∑ i, wholeC i j = 1 :=
  map_col_sum RestEnergy.turnWalk RestEnergy.turnWalk_col_sum j

theorem keptC_row_sum (h : Fin 5) (i : EndpointWeights.Retained h) : ∑ j, keptC h i j = 1 :=
  map_row_sum (EndpointWeights.traced h) (EndpointWeights.traced_row_sum h) i

theorem keptC_col_sum (h : Fin 5) (j : EndpointWeights.Retained h) : ∑ i, keptC h i j = 1 :=
  map_col_sum (EndpointWeights.traced h) (EndpointWeights.traced_col_sum h) j

/-- `K(1) + 𝟙𝟙ᵀ/320` of the whole figure is a unit (`full_N_one`). -/
theorem wholeC_isUnit :
    IsUnit (kernel wholeC 1 + Matrix.vecMulVec (fun _ => ((320 : ℕ) : ℂ)⁻¹) (fun _ => (1 : ℂ))) := by
  have hu := isUnit_of_rat RestEnergy.turnWalk EndpointWeights.full_N_one
  rw [RestEnergy.card_turn] at hu
  exact hu

/-- `K(1) + 𝟙𝟙ᵀ/296` of the kept turns is a unit (`traced_N_one`). -/
theorem keptC_isUnit (h : Fin 5) :
    IsUnit (kernel (keptC h) 1 + Matrix.vecMulVec (fun _ => ((296 : ℕ) : ℂ)⁻¹) (fun _ => (1 : ℂ))) := by
  have hu := isUnit_of_rat (EndpointWeights.traced h) (EndpointWeights.traced_N_one h)
  rw [EndpointWeights.card_retained] at hu
  exact hu

/-! ## The unit root is simple -/

/-- **The unit root of the walk on the `320` turns is simple**, with `r = 𝟙/320` and `l = 𝟙`. -/
theorem simpleRoot_whole : OneDenominator.SimpleRoot wholeC 1 (fun _ => (320 : ℂ)⁻¹) (fun _ => 1) := by
  have hs := OneDenominator.simpleRoot_unitSums (T := wholeC) (m := 320) RestEnergy.card_turn
    (by norm_num) wholeC_row_sum wholeC_col_sum wholeC_isUnit
  rw [Nat.cast_ofNat] at hs
  exact hs

/-- **The unit root of the traced chain on the `296` kept turns is simple**, with `r = 𝟙/296` and
`l = 𝟙`. -/
theorem simpleRoot_kept (h : Fin 5) :
    OneDenominator.SimpleRoot (keptC h) 1 (fun _ => (296 : ℂ)⁻¹) (fun _ => 1) := by
  have hs := OneDenominator.simpleRoot_unitSums (T := keptC h) (m := 296)
    (EndpointWeights.card_retained h) (by norm_num) (keptC_row_sum h) (keptC_col_sum h) (keptC_isUnit h)
  rw [Nat.cast_ofNat] at hs
  exact hs

/-! ## The motion of the root under a phase on a set of turns -/

/-- **A phase on a set of turns moves the root of the whole figure by the share of the set**: for the family
`wholeC diag(e^{-i v c [j ∈ A]})` there is a root function `zs` with `zs 0 = 1`, `zs'(0) = i c |A|/320`, unique
near `(0, 1)`, and `-i zs'(0)/zs(0) = c |A|/320`; every root function through `(0, 1)` continuous at `0` has
the same value. -/
theorem motion_whole (A : Finset RestEnergy.Turn) (c : ℂ) :
    (∃ zs : ℂ → ℂ, zs 0 = 1 ∧ HasDerivAt zs (Complex.I * c * A.card / 320) 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (wholeC * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * v * (if i ∈ A then c else 0))) (zs v)).det = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (1 : ℂ)), (kernel (wholeC * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * p.1 * (if i ∈ A then c else 0))) p.2).det = 0 ↔ p.2 = zs p.1) ∧
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / 320) ∧
    (∀ zs : ℂ → ℂ, zs 0 = 1 → ContinuousAt zs 0 →
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (wholeC * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * v * (if i ∈ A then c else 0))) (zs v)).det = 0) →
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / 320) := by
  have key := OneDenominator.phase_mark_exp (T := wholeC) (m := 320) RestEnergy.card_turn (by norm_num)
    wholeC_row_sum wholeC_col_sum wholeC_isUnit A c
  rw [Nat.cast_ofNat] at key
  exact key

/-- **The same on the kept turns**: a phase on a set `A` of kept turns moves the root of the traced chain by
`c |A|/296`. -/
theorem motion_kept (h : Fin 5) (A : Finset (EndpointWeights.Retained h)) (c : ℂ) :
    (∃ zs : ℂ → ℂ, zs 0 = 1 ∧ HasDerivAt zs (Complex.I * c * A.card / 296) 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (keptC h * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * v * (if i ∈ A then c else 0))) (zs v)).det = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (1 : ℂ)), (kernel (keptC h * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * p.1 * (if i ∈ A then c else 0))) p.2).det = 0 ↔ p.2 = zs p.1) ∧
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / 296) ∧
    (∀ zs : ℂ → ℂ, zs 0 = 1 → ContinuousAt zs 0 →
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (keptC h * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * v * (if i ∈ A then c else 0))) (zs v)).det = 0) →
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / 296) := by
  have key := OneDenominator.phase_mark_exp (T := keptC h) (m := 296) (EndpointWeights.card_retained h)
    (by norm_num) (keptC_row_sum h) (keptC_col_sum h) (keptC_isUnit h) A c
  rw [Nat.cast_ofNat] at key
  exact key

/-- The kept turns, as turns. -/
def keptTurns (h : Fin 5) : Finset RestEnergy.Turn :=
  (Finset.univ : Finset (EndpointWeights.Retained h)).map (Function.Embedding.subtype _)

/-- The kept turns whose line out is `h`, as turns. -/
def keptAlong (h : Fin 5) : Finset RestEnergy.Turn :=
  (MarkedOpenResponse.retainedAlong h).map (Function.Embedding.subtype _)

set_option linter.constructorNameAsVariable false in
/-- A turn is kept when it does not start at a recorded arrival. -/
theorem mem_keptTurns (h : Fin 5) (τ : RestEnergy.Turn) :
    τ ∈ keptTurns h ↔ τ.1.1 ∉ RestEnergy.sourceArrivals h := by
  simp only [keptTurns, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro hτ
    obtain ⟨α, hατ⟩ := hτ
    subst hατ
    exact α.2
  · intro hτ
    exact ⟨⟨τ, hτ⟩, rfl⟩

set_option linter.constructorNameAsVariable false in
/-- The kept turns along `h`: kept, and leaving along `h`. -/
theorem mem_keptAlong (h : Fin 5) (τ : RestEnergy.Turn) :
    τ ∈ keptAlong h ↔ τ.1.1 ∉ RestEnergy.sourceArrivals h ∧ τ.1.2 = h := by
  simp only [keptAlong, MarkedOpenResponse.retainedAlong, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hτ
    obtain ⟨α, hα, hατ⟩ := hτ
    subst hατ
    exact ⟨α.2, hα⟩
  · intro hτ
    exact ⟨⟨τ, hτ.1⟩, hτ.2, rfl⟩

theorem card_keptTurns (h : Fin 5) : (keptTurns h).card = 296 := by
  rw [keptTurns, Finset.card_map, Finset.card_univ, EndpointWeights.card_retained]

theorem card_keptAlong (h : Fin 5) : (keptAlong h).card = 60 := by
  rw [keptAlong, Finset.card_map, MarkedOpenResponse.card_retainedAlong]

/-- **The values on the whole figure**: with `c = 1`, the kept turns along `h` move the root of the whole
figure by `60/320`, all the kept turns by `296/320`. -/
theorem motion_whole_values (h : Fin 5) :
    ((∃ zs, IsRootFunction wholeC (keptAlong h) 1 zs) ∧
      ∀ zs, IsRootFunction wholeC (keptAlong h) 1 zs → -Complex.I * (deriv zs 0 / zs 0) = 60 / 320) ∧
    ((∃ zs, IsRootFunction wholeC (keptTurns h) 1 zs) ∧
      ∀ zs, IsRootFunction wholeC (keptTurns h) 1 zs → -Complex.I * (deriv zs 0 / zs 0) = 296 / 320) := by
  obtain ⟨e1, a1⟩ := rootFunction_rate RestEnergy.card_turn (by norm_num) wholeC_row_sum wholeC_col_sum
    wholeC_isUnit (keptAlong h) 1
  obtain ⟨e2, a2⟩ := rootFunction_rate RestEnergy.card_turn (by norm_num) wholeC_row_sum wholeC_col_sum
    wholeC_isUnit (keptTurns h) 1
  refine ⟨⟨e1, fun zs hz => ?_⟩, ⟨e2, fun zs hz => ?_⟩⟩
  · rw [a1 zs hz, card_keptAlong]
    norm_num
  · rw [a2 zs hz, card_keptTurns]
    norm_num

/-- **The values on the kept turns**: with `c = 1`, the kept turns along `h` move the root of the traced
chain by `60/296`, all the kept turns by `1`. -/
theorem motion_kept_values (h : Fin 5) :
    ((∃ zs, IsRootFunction (keptC h) (MarkedOpenResponse.retainedAlong h) 1 zs) ∧
      ∀ zs, IsRootFunction (keptC h) (MarkedOpenResponse.retainedAlong h) 1 zs →
        -Complex.I * (deriv zs 0 / zs 0) = 60 / 296) ∧
    ((∃ zs, IsRootFunction (keptC h) Finset.univ 1 zs) ∧
      ∀ zs, IsRootFunction (keptC h) Finset.univ 1 zs → -Complex.I * (deriv zs 0 / zs 0) = 1) := by
  obtain ⟨e1, a1⟩ := rootFunction_rate (EndpointWeights.card_retained h) (by norm_num) (keptC_row_sum h)
    (keptC_col_sum h) (keptC_isUnit h) (MarkedOpenResponse.retainedAlong h) 1
  obtain ⟨e2, a2⟩ := rootFunction_rate (EndpointWeights.card_retained h) (by norm_num) (keptC_row_sum h)
    (keptC_col_sum h) (keptC_isUnit h) Finset.univ 1
  refine ⟨⟨e1, fun zs hz => ?_⟩, ⟨e2, fun zs hz => ?_⟩⟩
  · rw [a1 zs hz, MarkedOpenResponse.card_retainedAlong]
    norm_num
  · rw [a2 zs hz, Finset.card_univ, EndpointWeights.card_retained]
    norm_num

/-- **The same share**: the ratio of the two motions of the whole figure is the motion `60/296` of the kept
turns; at the coefficient `9/250 · x` this motion is the registered weight `weightTwo x`. -/
theorem same_share : ((60 : ℂ) / 320) / (296 / 320) = 60 / 296 ∧
    ∀ x : ℝ, (9 / 250 * x) * 60 / 296 = EndpointWeights.weightTwo x := by
  refine ⟨by norm_num, fun x => ?_⟩
  rw [EndpointWeights.weightTwo_eq]
  ring

/-- **The motion is the registered weight**: under the phase on the sixty kept turns along `h` with the
coefficient `9/250 · x`, every root function of the traced chain moves at the rate `weightTwo x`. -/
theorem motion_registered (h : Fin 5) (x : ℝ) :
    (∃ zs, IsRootFunction (keptC h) (MarkedOpenResponse.retainedAlong h) ((9 / 250 * x : ℝ) : ℂ) zs) ∧
      ∀ zs, IsRootFunction (keptC h) (MarkedOpenResponse.retainedAlong h) ((9 / 250 * x : ℝ) : ℂ) zs →
        -Complex.I * (deriv zs 0 / zs 0) = (EndpointWeights.weightTwo x : ℂ) := by
  obtain ⟨e, a⟩ := rootFunction_rate (EndpointWeights.card_retained h) (by norm_num) (keptC_row_sum h)
    (keptC_col_sum h) (keptC_isUnit h) (MarkedOpenResponse.retainedAlong h) ((9 / 250 * x : ℝ) : ℂ)
  refine ⟨e, fun zs hz => ?_⟩
  rw [a zs hz, MarkedOpenResponse.card_retainedAlong, EndpointWeights.weightTwo_eq]
  push_cast
  ring

/-! ## The response between two ends -/

/-- **The response between two ends over the response of the closed end**: on the kept turns, with the mark
`D = diag(c [α ∈ retainedAlong h])` and `r = 𝟙/296`, for every reading `jB` of nonzero total the ratio tends
to `c · 60/296` as `z → 1`. -/
theorem sourced_kept (h : Fin 5) (c : ℂ) (jB : EndpointWeights.Retained h → ℂ) (hjB : ∑ i, jB i ≠ 0) :
    Tendsto (fun z => (jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ ((z • (keptC h * Matrix.diagonal fun α =>
        if α ∈ MarkedOpenResponse.retainedAlong h then c else 0)) *ᵥ fun _ => (296 : ℂ)⁻¹))) /
        (jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ fun _ => (296 : ℂ)⁻¹))) (𝓝[≠] 1) (𝓝 (c * 60 / 296)) := by
  have hs := simpleRoot_kept h
  have hr : jB ⬝ᵥ (fun _ => (296 : ℂ)⁻¹) ≠ 0 := by
    simp only [dotProduct]
    rw [← Finset.sum_mul]
    exact mul_ne_zero hjB (by norm_num)
  have hlim := OneDenominator.sourced_ratio hs (Matrix.diagonal fun α =>
    if α ∈ MarkedOpenResponse.retainedAlong h then c else 0) jB hr
  have hval : (fun _ => (1 : ℂ)) ⬝ᵥ ((Matrix.diagonal fun α =>
      if α ∈ MarkedOpenResponse.retainedAlong h then c else 0) *ᵥ fun _ => (296 : ℂ)⁻¹) =
      c * 60 / 296 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, one_mul]
    rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      MarkedOpenResponse.card_retainedAlong]
    push_cast
    ring
  rw [inv_one, hval] at hlim
  exact hlim

/-- A reading of total zero sees no closed response at any `z`: where the kernel is a unit, `K(z) r = (1 - z) r`
gives `K(z)⁻¹ r = (1 - z)⁻¹ r`; elsewhere the inverse is `0`. -/
theorem closed_response_zero (h : Fin 5) (jB : EndpointWeights.Retained h → ℂ) (hjB : ∑ i, jB i = 0)
    (z : ℂ) : jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ fun _ => (296 : ℂ)⁻¹) = 0 := by
  have hs := simpleRoot_kept h
  have hjr : jB ⬝ᵥ (fun _ => (296 : ℂ)⁻¹) = 0 := by
    simp only [dotProduct]
    rw [← Finset.sum_mul, hjB, zero_mul]
  by_cases hK : IsUnit (kernel (keptC h) z).det
  · have hz : z ≠ 1 := by
      rintro rfl
      have h0 := (OneDenominator.kernel_ker hs).1
      rw [inv_one] at h0
      rw [h0] at hK
      exact not_isUnit_zero hK
    have h1z : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    have hKr : kernel (keptC h) z *ᵥ (fun _ => (296 : ℂ)⁻¹) = (1 - z) • (fun _ => (296 : ℂ)⁻¹) := by
      rw [OneDenominator.kernel_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hs.right,
        one_smul, sub_smul, one_smul]
    have e1 : (kernel (keptC h) z)⁻¹ *ᵥ (kernel (keptC h) z *ᵥ (fun _ => (296 : ℂ)⁻¹)) =
        fun _ => (296 : ℂ)⁻¹ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]
    rw [hKr, Matrix.mulVec_smul] at e1
    have hinv : (kernel (keptC h) z)⁻¹ *ᵥ (fun _ => (296 : ℂ)⁻¹) =
        (1 - z)⁻¹ • (fun _ => (296 : ℂ)⁻¹) := by
      calc (kernel (keptC h) z)⁻¹ *ᵥ (fun _ => (296 : ℂ)⁻¹)
          = (1 - z)⁻¹ • ((1 - z) • ((kernel (keptC h) z)⁻¹ *ᵥ (fun _ => (296 : ℂ)⁻¹))) := by
            rw [smul_smul, inv_mul_cancel₀ h1z, one_smul]
        _ = (1 - z)⁻¹ • (fun _ => (296 : ℂ)⁻¹) := by rw [e1]
    rw [hinv, dotProduct_smul, hjr, smul_zero]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hK, Matrix.zero_mulVec, dotProduct_zero]

/-- **Control: a reading of total zero.** The closed response vanishes at every `z`, the ratio of the
responses is `0` at every `z`, and its limit is `c · 60/296` exactly when `c = 0`: the total `Σ jB ≠ 0` cannot
be dropped. -/
theorem sourced_kept_control (h : Fin 5) (c : ℂ) (jB : EndpointWeights.Retained h → ℂ)
    (hjB : ∑ i, jB i = 0) :
    (∀ z : ℂ, jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ fun _ => (296 : ℂ)⁻¹) = 0) ∧
    (Tendsto (fun z => (jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ ((z • (keptC h * Matrix.diagonal fun α =>
        if α ∈ MarkedOpenResponse.retainedAlong h then c else 0)) *ᵥ fun _ => (296 : ℂ)⁻¹))) /
        (jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ fun _ => (296 : ℂ)⁻¹))) (𝓝[≠] 1) (𝓝 (c * 60 / 296)) ↔
      c = 0) := by
  refine ⟨closed_response_zero h jB hjB, ?_⟩
  have hfun : (fun z => (jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ ((z • (keptC h * Matrix.diagonal fun α =>
      if α ∈ MarkedOpenResponse.retainedAlong h then c else 0)) *ᵥ fun _ => (296 : ℂ)⁻¹))) /
      (jB ⬝ᵥ ((kernel (keptC h) z)⁻¹ *ᵥ fun _ => (296 : ℂ)⁻¹))) = fun _ => 0 := by
    funext z
    rw [closed_response_zero h jB hjB z, div_zero]
  rw [hfun]
  constructor
  · intro ht
    have h0 : c * 60 / 296 = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    rw [mul_div_assoc] at h0
    exact (mul_eq_zero.1 h0).resolve_right (by norm_num)
  · rintro rfl
    rw [zero_mul, zero_div]
    exact tendsto_const_nhds

/-! ## The emission of a complete return -/

/-- The graph of the sixteen joint outcomes has five lines at every point. -/
theorem degree_five : SimpleGraph.IsRegularOfDegree Problem.Graph.G 5 := Problem.Graph.degree_eq_five

/-- `DirectedSource.total_emission` on the sixteen joint outcomes: `(-s) Σ φ = Σ q`, `s = 5 - 4/z - z`. -/
theorem total_on_outcomes (j : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ) {z : ℝ} (hz0 : z ≠ 0)
    (hz : 4 - z ≠ 0) (hz' : 4 + z ≠ 0) {f : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ}
    (hf : DirectedSource.DirectedBalance Problem.Graph.G 5 j z f) :
    (-(5 - 4 / z - z)) * ∑ x, DirectedSource.pointField Problem.Graph.G 5 j z f x =
      ∑ x, DirectedSource.emitted Problem.Graph.G j x := by
  have e4 : ((5 : ℕ) : ℝ) - 1 = 4 := by norm_num
  have h4 : ((5 : ℕ) : ℝ) - 1 - z ≠ 0 := by rw [e4]; exact hz
  have h4' : ((5 : ℕ) : ℝ) - 1 + z ≠ 0 := by rw [e4]; exact hz'
  have key := DirectedSource.total_emission degree_five (by norm_num) hz0 h4 h4' hf
  have e : (-(5 - 4 / z - z) : ℝ) = -(((5 : ℕ) : ℝ) - (((5 : ℕ) : ℝ) - 1) / z - z) := by
    rw [e4, Nat.cast_ofNat]
  rw [e]
  exact key

/-- **The emission of a complete return totals the rest energy**: for an emission that emits at each joint
outcome the phase of a complete return, and every passage `f` that balances it, `(-s) Σ φ = R`. -/
theorem emission_total (h : Fin 5) (j : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ)
    (hj : DirectedSource.emitted Problem.Graph.G j = fun x => Reading.emitted h x) {z : ℝ} (hz0 : z ≠ 0)
    (hz : 4 - z ≠ 0) (hz' : 4 + z ≠ 0) {f : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ}
    (hf : DirectedSource.DirectedBalance Problem.Graph.G 5 j z f) :
    (-(5 - 4 / z - z)) * ∑ x, DirectedSource.pointField Problem.Graph.G 5 j z f x =
      RestEnergy.restEnergyRatio := by
  rw [total_on_outcomes j hz0 hz hz' hf, hj]
  exact Reading.sum_emitted h

/-- The emission `q x / 5` on each of the five lines out of `x` emits `q x` at `x`. -/
theorem emitted_spread (q : Problem.Graph.Vtx → ℝ) :
    DirectedSource.emitted Problem.Graph.G (fun x _ => q x / 5) = q := by
  funext x
  simp only [DirectedSource.emitted]
  rw [Finset.sum_const, Source.card_nbr degree_five x, nsmul_eq_mul]
  push_cast
  ring

/-- **Such an emission exists**: `q_x/5` on each of the five lines out of `x`, `q = Reading.emitted h`. -/
theorem emission_exists (h : Fin 5) :
    ∃ j : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ,
      DirectedSource.emitted Problem.Graph.G j = fun x => Reading.emitted h x :=
  ⟨fun x _ => Reading.emitted h x / 5, emitted_spread fun x => Reading.emitted h x⟩

/-- **Control: a source of total zero.** For the emission `b x / 5` of a source `b` with `Σ b = 0` the same
product is `0`. -/
theorem turn_source_total (b : Problem.Graph.Vtx → ℝ) (hb : ∑ x, b x = 0) {z : ℝ} (hz0 : z ≠ 0)
    (hz : 4 - z ≠ 0) (hz' : 4 + z ≠ 0) {f : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ}
    (hf : DirectedSource.DirectedBalance Problem.Graph.G 5 (fun x _ => b x / 5) z f) :
    (-(5 - 4 / z - z)) * ∑ x, DirectedSource.pointField Problem.Graph.G 5 (fun x _ => b x / 5) z f x =
      0 := by
  rw [total_on_outcomes _ hz0 hz hz' hf, emitted_spread b]
  exact hb

/-- The two ends of a turn: `1` at the joint outcome where it starts, `-1` at the one where it leads. -/
def turnEnds (τ : RestEnergy.Turn) (x : Problem.Graph.Vtx) : ℝ :=
  (if x = τ.1.1.1 then 1 else 0) - (if x = (RestEnergy.Turn.target τ).1 then 1 else 0)

theorem sum_turnEnds (τ : RestEnergy.Turn) : ∑ x, turnEnds τ x = 0 := by
  simp [turnEnds, Finset.sum_sub_distrib]

/-- **The two ends of a turn with the weights `1` and `-1`** give `(-s) Σ φ = 0`. -/
theorem turn_ends_total (τ : RestEnergy.Turn) {z : ℝ} (hz0 : z ≠ 0) (hz : 4 - z ≠ 0) (hz' : 4 + z ≠ 0)
    {f : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ}
    (hf : DirectedSource.DirectedBalance Problem.Graph.G 5 (fun x _ => turnEnds τ x / 5) z f) :
    (-(5 - 4 / z - z)) *
        ∑ x, DirectedSource.pointField Problem.Graph.G 5 (fun x _ => turnEnds τ x / 5) z f x = 0 :=
  turn_source_total (turnEnds τ) (sum_turnEnds τ) hz0 hz hz' hf

/-- **Control: `z ≠ 0` cannot be dropped.** At `z = 0` every emission balances itself (`f = j`), the field at
the points vanishes and the product is `0`, which is not the rest energy. -/
theorem emission_total_at_zero (j : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ) :
    DirectedSource.DirectedBalance Problem.Graph.G 5 j 0 j ∧
      (-(5 - 4 / (0 : ℝ) - 0)) * ∑ x, DirectedSource.pointField Problem.Graph.G 5 j 0 j x = 0 ∧
      (0 : ℝ) ≠ RestEnergy.restEnergyRatio := by
  refine ⟨fun x y _ => by simp, by simp [DirectedSource.pointField, DirectedSource.exitWeight], ?_⟩
  exact ne_of_lt (lt_trans (by norm_num) RestEnergy.restEnergyRatio_enclosure.1)

/-- **At `z = 1` no balance carries the emission of a complete return**: there `s = 0`, while the total is
`R > 0`. -/
theorem no_balance_at_one (h : Fin 5) (j : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ)
    (hj : DirectedSource.emitted Problem.Graph.G j = fun x => Reading.emitted h x)
    (f : Problem.Graph.Vtx → Problem.Graph.Vtx → ℝ) :
    ¬ DirectedSource.DirectedBalance Problem.Graph.G 5 j 1 f := by
  intro hf
  have key := emission_total h j hj one_ne_zero (by norm_num) (by norm_num) hf
  have e : (-(5 - 4 / (1 : ℝ) - 1)) = 0 := by norm_num
  rw [e, zero_mul] at key
  have hR : (0 : ℝ) < RestEnergy.restEnergyRatio :=
    lt_trans (by norm_num) RestEnergy.restEnergyRatio_enclosure.1
  linarith

end

end ClosedDescription.RootMotions
