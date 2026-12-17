import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TranscendentalUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.teichmullerUntilt {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (c : O) : UntiltField V ξ :=
  algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.CubeExtensionMemTube : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (mt : ℕ) (t : Fin mt → k) (j : ℕ) (F : EquivariantBoundaryVariety k K' j) (F'' : EquivariantBoundaryVariety k K'' (j + 1)) (c₀ : ℕ) (T : K'')
  (hT : Transcendental K' T), UntiltFieldIsValued V → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame F c₀ T F'' →
  ∀ P ∈ untiltTube (V := V) (t := t) F F.X, ∀ (c : O) [IsDomain (UntiltRing V P.ξ)], c ≠ 0 →
    untiltIdealNorm F.X F.π P ^ c₀ ≤ ((V.v c : NNReal) : ℝ) →
    extendByTranscendental P T hT (teichmullerUntilt V P.ξ c) ∈ untiltTube F'' F''.X ∧ untiltIdealNorm F''.X F''.π (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c)) = untiltIdealNorm F.X F.π P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.CubeLiftHasCenterOnBlowup [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (c₀ : ℕ) (hT : Transcendental K' T),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame X'.F c₀ T X''.F →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))), P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X →
    ∃ c : O, c ≠ 0 ∧ untiltIdealNorm X'.F.X X'.F.π P ^ c₀ ≤ ((V.v c : NNReal) : ℝ) ∧
      ∀ [IsDomain (UntiltRing V P.ξ)], ∃ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r), IsCenter (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c)) R

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
