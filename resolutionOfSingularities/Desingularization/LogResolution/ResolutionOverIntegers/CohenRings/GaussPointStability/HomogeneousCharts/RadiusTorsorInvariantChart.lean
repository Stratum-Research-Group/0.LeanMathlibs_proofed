import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

def RadiusTorsorBlowupIsLogRegular (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t)
  (W V' : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (Wp Vp : PointSpace Λ K'),
  F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F.toEquivariantBoundaryVariety V' Nn Dd →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F.toEquivariantBoundaryVariety V' Nn Dd r T F' → F'.IsBlowupModel Wp → IsOpenSubspace Vp Wp → Vp.Nonempty → F'.G.IsCoveredByHomogeneousCharts Vp →
  (∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R) →
  (∀ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r), IsLogRegularPrincipal (pullback F'.X F'.π) R) ∧
  (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K) (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r)), IsLogRegularPrincipal (pullback F.X F.π) R)

def ExistsInvariantChartOfRadiusTorsor (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t)
  (W V' : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (Wp Vp : PointSpace Λ K'),
  F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F.toEquivariantBoundaryVariety V' Nn Dd →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F.toEquivariantBoundaryVariety V' Nn Dd r T F' → F'.IsBlowupModel Wp → IsOpenSubspace Vp Wp → Vp.Nonempty → F'.G.IsCoveredByHomogeneousCharts Vp →
  (∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R) →
  ¬ IsUnit (p : Λ) ∧
  ∀ R ∈ Vp, ∃ (E : Subalgebra Λ K') (c f : K), R ∈ spec E ∧ spec E ⊆ Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f ∧
    ParametersInBoundaryIdeal t E f ∧
    (∀ R₁ ∈ spec E, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r R₁ = Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K) T r R₁) ∧
    ∀ R₁ ∈ spec E, ∀ R'' ∈ normalizedBlowup {R₁} (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K) T r),
      pullback F'.X F'.π R'' = spanIn R'' {algebraMap K K' f} ∧
      pullback F.X F.π (comapBase (K := K) R'') = spanIn (comapBase (K := K) R'') {f}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
