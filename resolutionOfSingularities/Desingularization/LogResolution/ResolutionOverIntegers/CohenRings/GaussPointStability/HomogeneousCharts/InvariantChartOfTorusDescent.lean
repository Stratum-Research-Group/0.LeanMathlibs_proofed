import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.BlowupMonomialChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ExistsInvariantChartOfTorusDescent : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] [Field K''] [Algebra Λ K''] [FaithfulSMul Λ K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower Λ K K''] [IsScalarTower Λ K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ) (t : Fin mt → Λ) (φ : Λ →+* Λ)
  (F₀ : EquivariantBoundaryVariety Λ K 0) (N l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (X'' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf Λ K') (r : ℕ) (T : K'') (Wp Vp : PointSpace Λ K''),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  ¬ IsUnit (p : Λ) ∧
  ∀ R ∈ Vp, ∃ (E : Subalgebra Λ K'') (c f : K'), R ∈ spec E ∧ spec E ⊆ Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f ∧
    ParametersInBoundaryIdeal t E f ∧
    (∀ R₁ ∈ spec E, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r R₁ = Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r R₁) ∧
    ∀ R₁ ∈ spec E, ∀ R'' ∈ normalizedBlowup {R₁} (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r),
      pullback X''.F.X X''.F.π R'' = spanIn R'' {algebraMap K' K'' f} ∧
      pullback X'.F.X X'.F.π (comapBase (K := K') R'') = spanIn (comapBase (K := K') R'') {f}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
