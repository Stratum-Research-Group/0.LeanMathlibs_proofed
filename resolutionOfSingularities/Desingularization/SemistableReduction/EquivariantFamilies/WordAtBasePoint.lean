import Desingularization.SemistableReduction.EquivariantFamilies.FiberGroupAction

open Set

namespace Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem isGenericFamilyOver_curry_iff_algebraicIndependent (L : IntermediateField k κ) (α : Fin (M * N) → κ) :
    Desingularization.AbsorbingWords.IsGenericFamilyOver k (L : Set κ) (fun i j => α (finProdFinEquiv (i, j))) ↔ AlgebraicIndependent L α := by
  rw [Desingularization.AbsorbingWords.isGenericFamilyOver_iff_isGenericOver_uncurry, Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent]
  exact algebraicIndependent_equiv finProdFinEquiv

variable (h) in
def wordAtBasePoint (α : Fin (M * N) → κ) (s : κ) (w : Y) : Y := ((h w α s).1 (S.fiberBasePoint w)).1

theorem family_apply_toAut_smul (E : ExtendsEquivariantly S R sh u h) (g : 𝒜) {y₀ y₁ : Y} (e : g • y₀ = y₁)
    (α : Fin (M * N) → κ) (s : κ) (y : S.Fiber y₀) (y' : S.Fiber y₁) (hy : y'.1 = g • y.1)
    (hu : MvPolynomial.aeval α (u y₀) ≠ 0) :
    ((h y₁ (fun i => S.res g (α i)) (S.res g s)).1 y').1 = g • ((h y₀ α s).1 y).1 := by
  subst e
  exact E.smul g y₀ α s y y' hu hy

theorem wordAtBasePoint_toAut_smul (E : ExtendsEquivariantly S R sh u h) (g : 𝒜) {w : Y} (α : Fin (M * N) → κ) (s : κ)
    (hu : MvPolynomial.aeval α (u w) ≠ 0) :
    wordAtBasePoint h (fun i => S.res g (α i)) (S.res g s) (g • w) = g • wordAtBasePoint h α s w :=
  family_apply_toAut_smul E g rfl α s (S.fiberBasePoint w) (S.fiberBasePoint (g • w)) rfl hu

theorem family_apply_eq_wordAtBasePoint (E : ExtendsEquivariantly S R sh u h) {y₀ : Y} {α : Fin (M * N) → κ}
    (hu : MvPolynomial.aeval α (u y₀) ≠ 0) (s : κ) (y : S.Fiber y₀) :
    ((h y₀ α s).1 y).1 = wordAtBasePoint h α s y.1 := by
  obtain ⟨g, hg, e⟩ := S.Gp_trans y₀ y.1 y.2.symm
  have h1 := family_apply_toAut_smul E g e α s (S.fiberBasePoint y₀) (S.fiberBasePoint y.1) e.symm hu
  have h2 : ∀ c, S.res g c = c := fun c => by rw [S.Gp_res g hg]; rfl
  simp only [h2] at h1
  rw [wordAtBasePoint, h1]
  exact (h y₀ α s).2.1 g hg (S.fiberBasePoint y₀) y e.symm

theorem wordAtBasePoint_eq_evalShape (E : ExtendsEquivariantly S R sh u h) {w : Y} {α : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi w)) α) (s : κ) :
    wordAtBasePoint h α s w = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s w :=
  E.gen w α s (S.fiberBasePoint w) hα

theorem aeval_ne_zero_of_algebraicIndependent {L : IntermediateField k κ} {P : ℕ} {α : Fin P → κ}
    (hα : AlgebraicIndependent L α) {f : MvPolynomial (Fin P) L} (hf : f ≠ 0) :
    MvPolynomial.aeval α f ≠ 0 := fun e => hf (hα.eq_zero_of_aeval_eq_zero f e)

variable (h) in
def wordProduct : (m : ℕ) → (Fin m → Fin (M * N) → κ) → (Fin m → κ) → Y → Y
  | 0, _, _, w => w
  | m + 1, α, s, w => wordAtBasePoint h (α 0) (s 0) (wordProduct m (fun j => α j.succ) (fun j => s j.succ) w)

theorem valueWord_succ {G : Type*} [Group G] {P : ℕ} (h' : (Fin P → κ) → κ → G) {m : ℕ}
    (α : Fin (m + 1) → Fin P → κ) (s : Fin (m + 1) → κ) :
    Desingularization.AbsorbingWords.valueWord h' (fun _ => 1) α s =
      h' (α 0) (s 0) * Desingularization.AbsorbingWords.valueWord h' (fun _ => 1) (fun j => α j.succ) (fun j => s j.succ) := by
  simp [Desingularization.AbsorbingWords.valueWord, List.ofFn_succ]

theorem valueWord_apply_eq_wordProduct (E : ExtendsEquivariantly S R sh u h) : ∀ (m : ℕ) (α : Fin m → Fin (M * N) → κ)
    (s : Fin m → κ) {y₀ : Y}, (∀ j, MvPolynomial.aeval (α j) (u y₀) ≠ 0) → ∀ y : S.Fiber y₀,
    ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) α s).1 y).1 = wordProduct h m α s y.1
  | 0, α, s, y₀, _, y => rfl
  | m + 1, α, s, y₀, hu, y => by
    rw [valueWord_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, family_apply_eq_wordAtBasePoint E (hu 0),
      valueWord_apply_eq_wordProduct E m _ _ (fun j => hu j.succ) y]
    rfl

theorem wordProduct_toAut_smul (E : ExtendsEquivariantly S R sh u h) (g : 𝒜) : ∀ (m : ℕ) (α : Fin m → Fin (M * N) → κ)
    (s : Fin m → κ) (w : Y), (∀ j i, S.res g (α j i) = α j i) →
    (∀ j w, MvPolynomial.aeval (α j) (u w) ≠ 0) →
    wordProduct h m α (fun j => S.res g (s j)) (g • w) = g • wordProduct h m α s w
  | 0, α, s, w, _, _ => rfl
  | m + 1, α, s, w, hc, hu => by
    have ih := wordProduct_toAut_smul E g m (fun j => α j.succ) (fun j => s j.succ) w (fun j => hc j.succ)
      (fun j => hu j.succ)
    have h1 := wordAtBasePoint_toAut_smul E g (α 0) (s 0) (hu 0 (wordProduct h m (fun j => α j.succ) (fun j => s j.succ) w))
    simp only [hc] at h1
    change wordAtBasePoint h (α 0) (S.res g (s 0)) (wordProduct h m _ (fun j => S.res g (s j.succ)) (g • w)) = _
    rw [ih, h1]
    rfl

end Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
