import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.BoundarySubsets
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.isClosed_singleton_of_forall_specializes {Y : Scheme.{u}} {x : Y} (hx : ∀ y, y ⤳ x) :
    IsClosed ({x} : Set Y) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have h1 : x ⤳ y := specializes_iff_mem_closure.2 hy
  exact (h1.antisymm (hx y)).symm.eq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.windowColor_subset_boundary {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData)
    {W : Scheme.{u}} (ν : W ⟶ X.V) (m : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour T Θ X J ν m ⊆ ((X.π.comap ν).support : Set W) := by
  intro w hw
  obtain ⟨O, _, _, _, Vp, -, -, χ, L, γ, hL, tb, Jb, -, j, τb, hj, -, ⟨P', hP', hcl⟩, -⟩ := hw
  obtain ⟨x, hx, hxz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X.π X.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hL) j hj
  have hw' := hcl x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.isClosed_singleton_of_forall_specializes hx)
  rw [Scheme.IdealSheafData.support_comap]
  show ν.base w ∈ (X.π.support : Set X.V)
  rw [← hw', ← Scheme.Hom.comp_apply, hP']
  exact hxz

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.BoundarySubsets
