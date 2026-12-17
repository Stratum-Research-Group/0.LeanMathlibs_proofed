import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

noncomputable def seriesValue {F : Type u} [NormedField F] {α ρ : Type*} (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α)
    (φ : ∀ l, MvPowerSeries (Fin (n l)) κ) (π : A →+* F) (y : α → F) (l : ρ) : F :=
  ∑' d : Fin (n l) →₀ ℕ, π (algebraMap κ A (φ l d)) * ∏ i, y (arg l i) ^ d i

noncomputable def jacobian {α ρ : Type*} [Fintype ρ] [DecidableEq α] (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α)
    (φ : ∀ l, MvPowerSeries (Fin (n l)) κ) (G : α → MvPolynomial (α ⊕ ρ) A) (y₀ : α → A) : Matrix α α A :=
  Matrix.of fun j a =>
      aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inl a) (G j)) +
        ∑ l : ρ, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inr l) (G j)) *
          ∑ i : Fin (n l), if arg l i = a then algebraMap κ A (φ l (Finsupp.single i 1)) else 0

theorem exists_implicitPresentation {F : Type u} [NormedField F] {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ]
    [DecidableEq ρ]
    (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α) (φ : ∀ l, MvPowerSeries (Fin (n l)) κ)
    (G : α → MvPolynomial (α ⊕ ρ) A) (y₀ : α → A) (harg : ∀ l i, y₀ (arg l i) ∈ I)
    (hG : ∀ j, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j) ∈ I)
    (hJ : ∃ u : A, u * (jacobian n arg φ G y₀).det - 1 ∈ I) :
    ∃ (P : ImplicitPresentation κ I) (e : α ≃ Fin P.m) (f : ρ ≃ Fin P.r), (∀ a, P.y₀ (e a) = y₀ a) ∧
      (∀ l, algebraMap κ A (P.φ (f l) 0) = algebraMap κ A (φ l 0)) ∧
      (∀ (π : A →+* F) (y : Fin P.m → F) l, P.seriesValue π y (f l) = seriesValue n arg φ π (y ∘ e) l) ∧
      ∀ (π : A →+* F) (y : Fin P.m → F), P.IsSolutionAt π y ↔
        (∀ j, eval₂ π (Sum.elim (y ∘ e) (seriesValue n arg φ π (y ∘ e))) (G j) = 0) ∧
          ∀ a, ‖y (e a) - π (y₀ a)‖ < 1 := by
  classical
  let e := Fintype.equivFin α
  let f := Fintype.equivFin ρ
  let σ : α ⊕ ρ → Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ) := Sum.map e f
  have hσ : Function.Injective σ := Sum.map_injective.2 ⟨e.injective, f.injective⟩
  have hcomp : (Sum.elim (fun j => y₀ (e.symm j)) fun l => algebraMap κ A (φ (f.symm l) 0)) ∘ σ =
      Sum.elim y₀ fun l => algebraMap κ A (φ l 0) := by
    have key : ∀ x y : ρ, x = y → algebraMap κ A (φ x 0) = algebraMap κ A (φ y 0) := by
      rintro x _ rfl; rfl
    funext x
    rcases x with a | l
    · simp [σ]
    · simp only [σ, Function.comp, Sum.map_inr, Sum.elim_inr]
      exact key _ _ (by simp)
  let P : ImplicitPresentation κ I :=
    { m := Fintype.card α
      r := Fintype.card ρ
      n := fun l => n (f.symm l)
      arg := fun l i => e (arg (f.symm l) i)
      φ := fun l => φ (f.symm l)
      G := fun j => rename σ (G (e.symm j))
      y₀ := fun j => y₀ (e.symm j)
      harg := fun l i => by simpa using harg (f.symm l) i
      hG := fun j => by
        rw [aeval_rename, hcomp]
        exact hG _
      hJ := by
        obtain ⟨u, hu⟩ := hJ
        refine ⟨u, ?_⟩
        convert hu using 3
        rw [← Matrix.det_submatrix_equiv_self e.symm (jacobian n arg φ G y₀)]
        congr 1
        ext j a
        simp only [Matrix.of_apply, Matrix.submatrix_apply, jacobian]
        refine congrArg₂ (· + ·) ?_ ?_
        · have h1 : (Sum.inl a : Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ)) = σ (Sum.inl (e.symm a)) := by
            simp [σ]
          rw [h1, pderiv_rename hσ, aeval_rename, hcomp]
        · conv_rhs => rw [← f.symm.sum_comp]
          refine Finset.sum_congr rfl fun l _ => ?_
          have h2 : (Sum.inr l : Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ)) =
              σ (Sum.inr (f.symm l)) := by simp [σ]
          rw [h2, pderiv_rename hσ, aeval_rename, hcomp]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Equiv.eq_symm_apply] }
  have key : ∀ x y : ρ, x = y → algebraMap κ A (φ x 0) = algebraMap κ A (φ y 0) := by
    rintro x _ rfl; rfl
  refine ⟨P, e, f, fun a => by simp [P], fun l => key _ _ (by simp), fun π y l => ?_, fun π y => ?_⟩
  · show seriesValue n arg φ π (y ∘ e) (f.symm (f l)) = _
    rw [Equiv.symm_apply_apply]
  have hphi : ∀ l, P.seriesValue π y l = seriesValue n arg φ π (y ∘ e) (f.symm l) := fun l => rfl
  have hcomp2 : (Sum.elim y (P.seriesValue π y)) ∘ σ = Sum.elim (y ∘ e) (seriesValue n arg φ π (y ∘ e)) := by
    funext x
    rcases x with a | l
    · rfl
    · simp only [Function.comp, σ, Sum.map_inr, Sum.elim_inr, hphi, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun a => ?_⟩
    · have := h1 (e j)
      simp only [P] at this
      rwa [eval₂_rename, hcomp2, Equiv.symm_apply_apply] at this
    · have := h2 (e a)
      simpa [P] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show eval₂ π (Sum.elim y (P.seriesValue π y)) (rename σ (G (e.symm j))) = 0
      rw [eval₂_rename, hcomp2]
      exact h1 _
    · have := h2 (e.symm j)
      simpa [P] using this

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
