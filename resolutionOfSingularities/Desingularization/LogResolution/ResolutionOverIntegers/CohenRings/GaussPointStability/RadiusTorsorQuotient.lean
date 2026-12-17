import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeLiftCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (X'' : FrameOverBase F₀.toEquivariantBoundaryVariety (l + 1) K'')
    (Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F → TubeCoveredByUntiltPoints V t X''.F → 0 < r →
  X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T →
  X'.F.IsAdmissibleIdeal X'.F.X X'.F.π → X'.F.IsAdmissibleIdeal X'.F.X Dd →
  X''.F.IsBlowupModel Wp → IsOpenSubspace Vp Wp → Vp.Nonempty → X''.F.G.IsCoveredByHomogeneousCharts Vp →
  (∀ R ∈ Vp, ∃ m₁ m₂ : K', pullToExtension X'.F.X X'.F.π R = spanIn R {algebraMap K' K'' m₁} ∧
    pullToExtension X'.F.X Dd R = spanIn R {algebraMap K' K'' m₂} ∧ IsUnitIn R (algebraMap K' K'' (m₂ / m₁) * T ^ r)) →
  (∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback X''.F.X X''.F.π) R) → IsEquivariant V t (some N) X'' Vp →
  IsBoundaryRadiusTorsor X'.F Dd r T X''.F →
  IsEquivariant V t (some N) X' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.ExistsLiftOfOpenMoveOfRadiusTorsor [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' X'.F.π Dd r T Wp Vp → IsBoundaryRadiusTorsor X'.F Dd r T X''.F →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))), ∀ Q, IsMove (some N) X' P Q true →
    ∃ (P'' Q'' : UntiltPoint V k K'' t) (vb : O), UntiltPointLiesOver P'' P ∧ UntiltPointLiesOver Q'' Q ∧
      P'' ∈ untiltTube X''.F (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) ∧ Q'' ∈ untiltTube X''.F X''.F.X ∧
      IsTiltAt P'' T vb ∧ IsTiltAt Q'' T vb ∧ untiltIdealNorm X''.F.X X''.F.π P'' = untiltIdealNorm X'.F.X X'.F.π P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.RadiusTorsorLiftHasCenterOnBlowup [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (hT : Transcendental K' T),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' X'.F.π Dd r T Wp Vp → IsBoundaryRadiusTorsor X'.F Dd r T X''.F →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))), P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X →
    ∃ c : O, c ≠ 0 ∧ ((V.v c : NNReal) : ℝ) ^ r = untiltIdealNorm X'.F.X X'.F.π P ∧
      ∀ [IsDomain (UntiltRing V P.ξ)], ∃ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r), IsCenter (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c)) R

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
