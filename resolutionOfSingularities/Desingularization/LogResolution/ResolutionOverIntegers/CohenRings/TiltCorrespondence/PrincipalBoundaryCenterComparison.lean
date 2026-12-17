import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOfPrincipalBoundary (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → spec D.R ⊆ F.X → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → spec D.Rb ⊆ Fb.X → Function.Surjective red →
    IsReductionCompatible V red D →
    (∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}) →
    (∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}) →
    D.IsMatchedWithPolyCondition V t T Tb →
    ∀ (P₁ P₂ : UntiltPoint V Λ K t) (τ₁ τ₂ : TiltPoint V kb Kb) (R₁ R₂ : Subalgebra Λ K) (Rb₁ Rb₂ : Subalgebra kb Kb),
      D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R => spanIn R (T : Set K))) P₁ R₁ →
      IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R => spanIn R (T : Set K))) P₂ R₂ →
      IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R => spanIn R (Tb : Set Kb))) τ₁ Rb₁ →
      IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R => spanIn R (Tb : Set Kb))) τ₂ Rb₂ →
      (R₂ ≤ R₁ ↔ Rb₂ ≤ Rb₁)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
