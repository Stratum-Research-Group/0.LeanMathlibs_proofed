import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable (k : Type u) [CommRing k]

def RadiusTorsorSubsetCubeBlowup : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K''] (j : ℕ) (F : EquivariantBoundaryVariety k K' j)
  (W V' : PointSpace k K') (N D : IdealSheaf k K') (r c₀ : ℕ) (T : K'') (F'' : EquivariantBoundaryVariety k K'' (j + 1)),
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r → 0 < c₀ → IsCubeFrame F c₀ T F'' →
  (∀ R ∈ V', idealMul (idealPow (pullback F.X F.π) (r * c₀)) D R ⊆ N R) →
  ∃ It, F''.IsAdmissibleIdeal F''.X It ∧ radiusTorsorOfIdeals F.G V' N D r T ⊆ normalizedBlowup F''.X It

def ExistsRadiusTorsorFrame : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ), F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r →
  IsCoherentIdeal V' N → IsCoherentIdeal V' D → F.G.IsHomogeneousIdeal V' N → F.G.IsHomogeneousIdeal V' D → (∀ R ∈ V', N R ⊆ D R) →
  (∀ R ∈ V', (∃ m ∈ boundaryMonoid (pullback F.X F.π) R, N R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, D R = spanIn R {m}) →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K'),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
  ∃ F' : EquivariantBoundaryVariety k K' (j + 1), F'.X = radiusTorsorOfIdeals F.G V' N D r T ∧ (∀ R' ∈ F'.X, F'.π R' = pullToExtension V' (pullback F.X F.π) R') ∧
    F'.p = F.p ∧
    (∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0)) ∧ T ∈ F'.G.pc (Fin.snoc 0 1) ∧
    (∀ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ →
      ∀ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T), IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r))

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
