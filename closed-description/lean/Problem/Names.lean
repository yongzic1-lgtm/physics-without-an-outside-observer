import Mathlib

/-!
# Theorem 0 in finite form (Brief G): complete descriptions and changes of names

Seat LC6. A table `p : X → N → ℝ` (things `x`, observations `n`).

(i) A *factorization* is `p x n = h (a x) (b n)` with `a`, `b` onto (`Factorization`); it is
*reduced* when `h` has distinct rows and distinct columns (`Factorization.Reduced`). A reduced one
exists (`theorem0_exists`: the labels are the rows and the columns of `p` themselves), and any two
reduced ones differ by unique bijections of the labels, which keep every entry (`theorem0_unique`).
These hold for all types; finiteness is not used.

(ii) For two finite types with square tables `h₁`, `h₂` (each element is observed by each element)
in which elements with the same row and the same column are equal (`Complete`), maps in both
directions that keep every entry are bijections (`theorem0_bijections`).
-/

namespace Problem.Names

universe u v w₁ w₂

section Factor

variable {X : Type u} {N : Type v}

/-- A factorization of the table `p` through labels `A` (of the things) and `L` (of the
observations): `p x n = h (a x) (b n)` with `a`, `b` onto. -/
structure Factorization (p : X → N → ℝ) (A : Type w₁) (L : Type w₂) where
  a : X → A
  b : N → L
  h : A → L → ℝ
  a_onto : Function.Surjective a
  b_onto : Function.Surjective b
  fac : ∀ x n, p x n = h (a x) (b n)

/-- Distinct rows and distinct columns. -/
def Factorization.Reduced {p : X → N → ℝ} {A : Type w₁} {L : Type w₂}
    (F : Factorization p A L) : Prop :=
  (∀ α α' : A, F.h α = F.h α' → α = α') ∧
    (∀ β β' : L, (fun α => F.h α β) = (fun α => F.h α β') → β = β')

/-- The labels of the things: their rows. -/
def RowLabel (p : X → N → ℝ) : Type u := Quotient (Setoid.ker p)

/-- The labels of the observations: their columns. -/
def ColLabel (p : X → N → ℝ) : Type v := Quotient (Setoid.ker fun n x => p x n)

/-- The table on the labels. -/
def tableQ (p : X → N → ℝ) : RowLabel p → ColLabel p → ℝ :=
  Quotient.lift₂ (s₁ := Setoid.ker p) (s₂ := Setoid.ker fun n x => p x n) (fun x n => p x n)
    (fun x₁ n₁ x₂ n₂ h1 h2 => by
      have h1' : p x₁ = p x₂ := h1
      have h2' : (fun x => p x n₁) = (fun x => p x n₂) := h2
      rw [h1']
      exact congrFun h2' x₂)

/-- The factorization through the rows and the columns of `p`. -/
def canonical (p : X → N → ℝ) : Factorization p (RowLabel p) (ColLabel p) where
  a := Quotient.mk (Setoid.ker p)
  b := Quotient.mk (Setoid.ker fun n x => p x n)
  h := tableQ p
  a_onto := Quotient.mk_surjective
  b_onto := Quotient.mk_surjective
  fac _ _ := rfl

theorem canonical_reduced (p : X → N → ℝ) : (canonical p).Reduced := by
  refine ⟨fun α α' h => ?_, fun β β' h => ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective (s := Setoid.ker p) α
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective (s := Setoid.ker p) α'
    apply Quotient.sound
    show p x = p y
    funext n
    exact congrFun h (Quotient.mk _ n)
  · obtain ⟨n, rfl⟩ := Quotient.mk_surjective (s := Setoid.ker fun n x => p x n) β
    obtain ⟨n', rfl⟩ := Quotient.mk_surjective (s := Setoid.ker fun n x => p x n) β'
    apply Quotient.sound
    show (fun x => p x n) = (fun x => p x n')
    funext x
    exact congrFun h (Quotient.mk _ x)

/-- **Theorem 0 (i), existence**: a factorization with distinct rows and distinct columns exists. -/
theorem theorem0_exists (p : X → N → ℝ) :
    ∃ (A : Type u) (L : Type v) (F : Factorization p A L), F.Reduced :=
  ⟨RowLabel p, ColLabel p, canonical p, canonical_reduced p⟩

/-- In a reduced factorization two things have one label iff they have the same row of `p`. -/
theorem Factorization.a_eq_iff {p : X → N → ℝ} {A : Type w₁} {L : Type w₂}
    (F : Factorization p A L) (hF : F.Reduced) (x y : X) : F.a x = F.a y ↔ p x = p y := by
  constructor
  · intro h
    funext n
    rw [F.fac, F.fac, h]
  · intro h
    apply hF.1
    funext β
    obtain ⟨n, rfl⟩ := F.b_onto β
    rw [← F.fac, ← F.fac, h]

/-- In a reduced factorization two observations have one label iff they have the same column. -/
theorem Factorization.b_eq_iff {p : X → N → ℝ} {A : Type w₁} {L : Type w₂}
    (F : Factorization p A L) (hF : F.Reduced) (n n' : N) :
    F.b n = F.b n' ↔ (fun x => p x n) = (fun x => p x n') := by
  constructor
  · intro h
    funext x
    show p x n = p x n'
    rw [F.fac, F.fac, h]
  · intro h
    apply hF.2
    funext α
    obtain ⟨x, rfl⟩ := F.a_onto α
    show F.h (F.a x) (F.b n) = F.h (F.a x) (F.b n')
    rw [← F.fac, ← F.fac]
    exact congrFun h x

/-- The bijection of the labels of the things between two reduced factorizations. -/
noncomputable def relabel {α₁ α₂ : Type*} (f₁ : X → α₁) (f₂ : X → α₂)
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂)
    (hiff : ∀ x y, f₁ x = f₁ y ↔ f₂ x = f₂ y) : α₁ ≃ α₂ where
  toFun c := f₂ (Function.surjInv h₁ c)
  invFun d := f₁ (Function.surjInv h₂ d)
  left_inv c := by
    show f₁ (Function.surjInv h₂ (f₂ (Function.surjInv h₁ c))) = c
    have e1 := Function.surjInv_eq h₂ (f₂ (Function.surjInv h₁ c))
    rw [← hiff] at e1
    rw [e1, Function.surjInv_eq h₁ c]
  right_inv d := by
    show f₂ (Function.surjInv h₁ (f₁ (Function.surjInv h₂ d))) = d
    have e1 := Function.surjInv_eq h₁ (f₁ (Function.surjInv h₂ d))
    rw [hiff] at e1
    rw [e1, Function.surjInv_eq h₂ d]

theorem relabel_apply {α₁ α₂ : Type*} (f₁ : X → α₁) (f₂ : X → α₂)
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂)
    (hiff : ∀ x y, f₁ x = f₁ y ↔ f₂ x = f₂ y) (x : X) :
    relabel f₁ f₂ h₁ h₂ hiff (f₁ x) = f₂ x := by
  show f₂ (Function.surjInv h₁ (f₁ x)) = f₂ x
  rw [← hiff]
  exact Function.surjInv_eq h₁ (f₁ x)

/-- **Theorem 0 (i), uniqueness**: two reduced factorizations differ by unique bijections `e`, `e'` of
the labels (`e (a x) = a' x`, `e' (b n) = b' n`), and these keep every entry. -/
theorem theorem0_unique {p : X → N → ℝ} {A : Type w₁} {L : Type w₂} {A' : Type w₁} {L' : Type w₂}
    (F : Factorization p A L) (F' : Factorization p A' L') (hF : F.Reduced) (hF' : F'.Reduced) :
    ∃! ee : (A ≃ A') × (L ≃ L'), (∀ x, ee.1 (F.a x) = F'.a x) ∧ (∀ n, ee.2 (F.b n) = F'.b n) ∧
      ∀ α β, F'.h (ee.1 α) (ee.2 β) = F.h α β := by
  have hA : ∀ x y, F.a x = F.a y ↔ F'.a x = F'.a y := fun x y => by
    rw [F.a_eq_iff hF, F'.a_eq_iff hF']
  have hL : ∀ n n', F.b n = F.b n' ↔ F'.b n = F'.b n' := fun n n' => by
    rw [F.b_eq_iff hF, F'.b_eq_iff hF']
  let e := relabel F.a F'.a F.a_onto F'.a_onto hA
  let e' := relabel F.b F'.b F.b_onto F'.b_onto hL
  have he : ∀ x, e (F.a x) = F'.a x := relabel_apply F.a F'.a F.a_onto F'.a_onto hA
  have he' : ∀ n, e' (F.b n) = F'.b n := relabel_apply F.b F'.b F.b_onto F'.b_onto hL
  refine ⟨(e, e'), ⟨he, he', ?_⟩, ?_⟩
  · intro α β
    obtain ⟨x, rfl⟩ := F.a_onto α
    obtain ⟨n, rfl⟩ := F.b_onto β
    show F'.h (e (F.a x)) (e' (F.b n)) = F.h (F.a x) (F.b n)
    rw [he, he', ← F.fac, ← F'.fac]
  · rintro ⟨f, f'⟩ ⟨hf, hf', -⟩
    have hf1 : ∀ x, f (F.a x) = F'.a x := hf
    have hf2 : ∀ n, f' (F.b n) = F'.b n := hf'
    refine Prod.ext ?_ ?_
    · apply Equiv.ext
      intro α
      obtain ⟨x, rfl⟩ := F.a_onto α
      show f (F.a x) = e (F.a x)
      rw [hf1 x, he x]
    · apply Equiv.ext
      intro β
      obtain ⟨n, rfl⟩ := F.b_onto β
      show f' (F.b n) = e' (F.b n)
      rw [hf2 n, he' n]

end Factor

section Square

/-- A square table in which elements with the same row and the same column are equal. -/
def Complete {E : Type*} (h : E → E → ℝ) : Prop :=
  ∀ x y, h x = h y → (fun w => h w x) = (fun w => h w y) → x = y

/-- A map that keeps every entry of complete tables is injective. -/
theorem injective_of_keeps {E₁ E₂ : Type*} {h₁ : E₁ → E₁ → ℝ} {h₂ : E₂ → E₂ → ℝ}
    (c₁ : Complete h₁) (f : E₁ → E₂) (hf : ∀ x y, h₂ (f x) (f y) = h₁ x y) :
    Function.Injective f := by
  intro x y hxy
  apply c₁ x y
  · funext w
    rw [← hf x w, ← hf y w, hxy]
  · funext w
    show h₁ w x = h₁ w y
    rw [← hf w x, ← hf w y, hxy]

/-- **Theorem 0 (ii)**: for two finite types with complete square tables, maps in both directions
that keep every entry are bijections. -/
theorem theorem0_bijections {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {h₁ : E₁ → E₁ → ℝ} {h₂ : E₂ → E₂ → ℝ} (c₁ : Complete h₁) (c₂ : Complete h₂)
    (f : E₁ → E₂) (g : E₂ → E₁) (hf : ∀ x y, h₂ (f x) (f y) = h₁ x y)
    (hg : ∀ x y, h₁ (g x) (g y) = h₂ x y) :
    Function.Bijective f ∧ Function.Bijective g := by
  have fi := injective_of_keeps c₁ f hf
  have gi := injective_of_keeps c₂ g hg
  have hc : Fintype.card E₁ = Fintype.card E₂ :=
    le_antisymm (Fintype.card_le_of_injective f fi) (Fintype.card_le_of_injective g gi)
  exact ⟨(Fintype.bijective_iff_injective_and_card f).2 ⟨fi, hc⟩,
    (Fintype.bijective_iff_injective_and_card g).2 ⟨gi, hc.symm⟩⟩

end Square

end Problem.Names
