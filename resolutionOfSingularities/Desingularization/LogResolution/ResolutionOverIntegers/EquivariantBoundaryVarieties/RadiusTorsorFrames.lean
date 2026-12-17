import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']
def IsRadiusTorsorChartData {j : ℕ} (G : TorusGrading k K j) (V' : PointSpace k K) (N D : IdealSheaf k K) (A : Subalgebra k K) (m₁ m₂ : K) : Prop :=
  IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ spec A ⊆ V' ∧ m₁ ∈ A ∧ m₂ ∈ A ∧ (∃ d, m₁ ∈ G.pc d) ∧ (∃ d, m₂ ∈ G.pc d) ∧
    ∀ R ∈ spec A, N R = spanIn R {m₁} ∧ D R = spanIn R {m₂}
def radiusTorsorOfIdeals {j : ℕ} (G : TorusGrading k K j) (V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ) (T : K') : PointSpace k K' :=
  {R' | ∃ A m₁ m₂, IsRadiusTorsorChartData G V' N D A m₁ m₂ ∧ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)}
end

variable (k : Type u) [CommRing k]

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
      (∀ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T), IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r)) ∧
      ∀ f : K, algebraMap K K' f ∈ radiusTorsorChart A m₁ m₂ r T ↔ f ∈ A) ∧
    (∀ w' : LocalSeminorm k K', w' ∈ F'.tube F'.X ↔ w'.R ∈ F'.X ∧ ∃ w : LocalSeminorm k K, w'.RestrictsTo w ∧ w ∈ F.tube V' ∧
      w'.v T ^ r * idealNorm V' D w = idealNorm V' N w) ∧
    ((∀ R ∈ V', IsLogRegular (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X F.π) R) → ∀ R' ∈ F'.X, IsLogRegular F'.π R')

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
