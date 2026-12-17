import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.TorusQuotientCoveredByHomogeneousCharts [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (c₀ : ℕ),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame X'.F c₀ T X''.F →
  X'.F.G.IsCoveredByHomogeneousCharts (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.CubeWeightIdealBlowupDescends [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (c₀ : ℕ),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame X'.F c₀ T X''.F →
  X''.F.G.IsHomogeneousIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) ∧ IsCosupportedIn Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) (pullback X''.F.X X''.F.π) ∧
  IsStableOn V t (some N) X'' Vp Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) ∧
  (∀ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r), IsLogRegularPrincipal (pullback X''.F.X X''.F.π) R) ∧
  (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)), IsLogRegularPrincipal (pullback X'.F.X X'.F.π) R) ∧
  (∃ W, X'.F.IsBlowupModel W ∧ IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))) W) ∧
  IsEquivariant V t (some N) X' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent
