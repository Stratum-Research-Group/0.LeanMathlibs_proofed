import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorModelDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ExistsRadiusTorsorModelOfCube [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (c₀ : ℕ),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame X'.F c₀ T X''.F →
  ∃ (W V' : PointSpace k K') (N' D' : IdealSheaf k K') (F' : EquivariantBoundaryVariety k K'' (l + 1)) (Jp : IdealSheaf k K''),
    X'.F.IsBlowupModel W ∧ IsOpenSubspace V' W ∧ V'.Nonempty ∧ X'.F.G.IsCoveredByHomogeneousCharts V' ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses X'.F V' N' D' ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame X'.F V' N' D' r T F' ∧ F'.IsAdmissibleIdeal F'.X Jp ∧ IsOpenSubspace Vp (normalizedBlowup F'.X Jp) ∧
    F'.G = X''.F.G ∧ ∀ R ∈ Vp, pullback F'.X F'.π R = pullback X''.F.X X''.F.π R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientIsOpenInModelOfCube [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (c₀ : ℕ),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame X'.F c₀ T X''.F →
  ∃ W, X'.F.IsBlowupModel W ∧ IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))) W

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
