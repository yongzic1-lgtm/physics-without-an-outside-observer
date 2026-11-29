import Mathlib
import Problem.WordsFive

/-!
# Theorem 1, the number of letters (Brief A), in both directions

Seat LC6. The equations (E1)-(E4) in the page's form (corrected copy, `m ≥ 2`): `PageE12`, `PageE3`,
`PageE4`. Letters with these equations exist in some group exactly for the following `m`:

* `exactly_five`: (E1)-(E4) for `m ≥ 2` exist iff `m = 5` (the quotient `U 5 ⧸ {1, ω}` is an example);
* `without_E4`: (E1)-(E3) exist iff `m ≡ 1 (mod 4)` (`m = 5, 9, 13, …`);
* `without_E3`: (E1), (E2), (E4) exist iff `m ≤ 5` (`m = 2, 3, 4, 5`): the universal groups `U 2`,
  `U 3`, `U 4` (decided, `D_E4_two`, `D_E4_three`, `D_E4_four`) and the quotients for `m = 5`.

The implications "letters exist ⟹ m" are `Problem.Words.m_eq_five`, `mod_four_of_E123`,
`le_five_of_E124` (any group); the examples are proved here. For `m = 5` (E4) is a consequence of
(E1)-(E3): `IsModel.pageE4`.
-/

namespace Problem.Words

section Page

variable {G : Type*} [Group G] {m : ℕ}

/-- (E1) and (E2) as the page writes them: every letter squares to `1`, and `g_s g_t = z g_t g_s`
for all `s ≠ t`, with one word `z ≠ 1`. -/
abbrev PageE12 (z : G) (g : Fin m → G) : Prop :=
  (∀ s, g s * g s = 1) ∧ (∀ s t, s ≠ t → g s * g t = z * (g t * g s)) ∧ z ≠ 1

/-- (E3): `g_1 g_2 ⋯ g_m ∈ {1, z}`. -/
abbrev PageE3 (z : G) (g : Fin m → G) : Prop := omega g = 1 ∨ omega g = z

/-- (E4): for every word `x` and every `s`, `x x = 1` and `x g_s = g_s x` imply
`x ∈ {1, z, g_s, z g_s}`. -/
abbrev PageE4 (z : G) (g : Fin m → G) : Prop :=
  ∀ x ∈ Subgroup.closure (Set.range g), ∀ s, x * x = 1 → x * g s = g s * x →
    x = 1 ∨ x = z ∨ x = g s ∨ x = z * g s

end Page

section Model5

variable {H : Type*} [Group H] {φ : U 5 →* H} {e : ZMod 2}

theorem IsModel.pageE12 (hM : IsModel φ e) : PageE12 (φ zU) (fun s => φ (gU s)) :=
  ⟨(rel_U.map φ).sq, (rel_U.map φ).anti, hM.z_ne_one⟩

theorem IsModel.pageE3 (hM : IsModel φ e) : PageE3 (φ zU) (fun s => φ (gU s)) := by
  show omega (fun s => φ (gU s)) = 1 ∨ omega (fun s => φ (gU s)) = φ zU
  rw [omega_map φ gU]
  exact hM.E3

theorem closure_le_range (φ : U 5 →* H) :
    Subgroup.closure (Set.range fun s => φ (gU s)) ≤ φ.range := by
  rw [Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  exact MonoidHom.mem_range.2 ⟨gU t, rfl⟩

/-- For `m = 5`, (E4) is a consequence of (E1)-(E3): it holds in every model. -/
theorem IsModel.pageE4 (hM : IsModel φ e) : PageE4 (φ zU) (fun s => φ (gU s)) := by
  intro x hx s h1 h2
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (closure_le_range φ hx)
  exact hM.E4 y s h1 h2

end Model5

/-! ## The universal groups for `m = 2, 3, 4` satisfy (E4) -/

set_option synthInstance.maxSize 4096 in
theorem D_E4_two : ∀ (x : U 2) (s : Fin 2), x * x = 1 → x * gU s = gU s * x →
    x = 1 ∨ x = zU ∨ x = gU s ∨ x = zU * gU s := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem D_E4_three : ∀ (x : U 3) (s : Fin 3), x * x = 1 → x * gU s = gU s * x →
    x = 1 ∨ x = zU ∨ x = gU s ∨ x = zU * gU s := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem D_E4_four : ∀ (x : U 4) (s : Fin 4), x * x = 1 → x * gU s = gU s * x →
    x = 1 ∨ x = zU ∨ x = gU s ∨ x = zU * gU s := by
  decide +kernel

theorem universal_pageE12 {m : ℕ} : PageE12 (zU : U m) gU := ⟨rel_U.sq, rel_U.anti, zU_ne_one⟩

theorem universal_pageE4 {m : ℕ} (h : ∀ (x : U m) (s : Fin m), x * x = 1 → x * gU s = gU s * x →
    x = 1 ∨ x = zU ∨ x = gU s ∨ x = zU * gU s) : PageE4 (zU : U m) gU :=
  fun x _ s h1 h2 => h x s h1 h2

/-! ## The three statements -/

/-- **Theorem 1, first sentence** (Brief A): for `m ≥ 2`, `m` letters with (E1)-(E4) exist in some
group if and only if `m = 5`. -/
theorem exactly_five {m : ℕ} (hm : 2 ≤ m) :
    (∃ (G : Type) (_ : Group G) (z : G) (g : Fin m → G),
      PageE12 z g ∧ PageE3 z g ∧ PageE4 z g) ↔ m = 5 := by
  constructor
  · rintro ⟨G, _, z, g, ⟨h1, h2, hz⟩, h3, h4⟩
    exact m_eq_five hm h1 h2 hz h3 h4
  · rintro rfl
    exact ⟨U 5 ⧸ NU 0, inferInstance, mkQ 0 zU, fun s => mkQ 0 (gU s),
      (model_mk 0).pageE12, (model_mk 0).pageE3, (model_mk 0).pageE4⟩

/-- **Theorem 1, without (E4)** (Brief A): for `m ≥ 2`, letters with (E1)-(E3) exist if and only if
`m ≡ 1 (mod 4)`, i.e. `m = 5, 9, 13, …`. -/
theorem without_E4 {m : ℕ} (hm : 2 ≤ m) :
    (∃ (G : Type) (_ : Group G) (z : G) (g : Fin m → G), PageE12 z g ∧ PageE3 z g) ↔
      m % 4 = 1 := by
  constructor
  · rintro ⟨G, _, z, g, ⟨h1, h2, hz⟩, h3⟩
    exact (mod_four_of_E123 hm h1 h2 hz h3).1
  · intro h4
    obtain ⟨H, _, f, -, hz, h3⟩ := (quotient_iff (by omega)).2 h4
    refine ⟨H, inferInstance, f zU, fun s => f (gU s),
      ⟨(rel_U.map f).sq, (rel_U.map f).anti, hz⟩, ?_⟩
    show omega (fun s => f (gU s)) = 1 ∨ omega (fun s => f (gU s)) = f zU
    rw [omega_map f gU]
    exact h3

/-- **Theorem 1, without (E3)** (Brief A, the corrected page): for `m ≥ 2`, letters with (E1), (E2),
(E4) exist if and only if `m ≤ 5`, i.e. `m = 2, 3, 4, 5`: the universal groups for `m = 2, 3, 4` and
the quotients for `m = 5`. -/
theorem without_E3 {m : ℕ} (hm : 2 ≤ m) :
    (∃ (G : Type) (_ : Group G) (z : G) (g : Fin m → G), PageE12 z g ∧ PageE4 z g) ↔
      m ≤ 5 := by
  constructor
  · rintro ⟨G, _, z, g, ⟨h1, h2, hz⟩, h4⟩
    exact le_five_of_E124 hm h1 h2 hz h4
  · intro h5
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨U 2, inferInstance, zU, gU, universal_pageE12, universal_pageE4 D_E4_two⟩
    · exact ⟨U 3, inferInstance, zU, gU, universal_pageE12, universal_pageE4 D_E4_three⟩
    · exact ⟨U 4, inferInstance, zU, gU, universal_pageE12, universal_pageE4 D_E4_four⟩
    · exact ⟨U 5 ⧸ NU 0, inferInstance, mkQ 0 zU, fun s => mkQ 0 (gU s),
        (model_mk 0).pageE12, (model_mk 0).pageE4⟩

end Problem.Words
