import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

structure TowerLevel (k : Type u) [CommRing k] (j : ℕ) where
  K : Type u
  [instFieldFunctionField : Field K]
  [instAlgebraFunctionField : Algebra k K]
  [faith : FaithfulSMul k K]
  F : EquivariantBoundaryVariety k K j
  exists_eq_span_singleton_of_isGenericTranslate : ∀ R ∈ F.X, IsPrincipalAt F.π R

attribute [instance] TowerLevel.instFieldFunctionField TowerLevel.instAlgebraFunctionField TowerLevel.faith

section
variable {k : Type u} [CommRing k]

theorem comap_refl {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) :
    R.comap (AlgEquiv.refl : K ≃ₐ[k] K).toAlgHom = R := by
  ext x
  simp

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower
