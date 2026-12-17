import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormFunctionTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CoherentTiltPair (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {m : ℕ} (t : Fin m → Λ) (jj : ℕ)
    extends TiltPairWithChartBasis V Λ K kb Kb t jj where
  cohere : ∀ D ∈ ch, ∀ D' ∈ ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb), D'.Corresponds V P τP →
    ((∃ j, D.IsChartLift V P j) ↔ (∃ τ, D.IsChartForm V τP τ))
  basis2 : ∀ D ∈ ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb), D.Corresponds V P τP →
    ∀ (O' : PointSpace Λ K) (Ob : PointSpace kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb),
    IsOpenSubspace O' F.X → IsOpenSubspace Ob Fb.X → IsCenterOfUntiltPointIn F.X P R → IsCenterOfTiltPointIn Fb.X τP Rb → R ∈ O' → Rb ∈ Ob →
    ∃ D' ∈ ch, D'.Corresponds V P τP ∧ spec D'.R ⊆ O' ∧ spec D'.Rb ⊆ Ob

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (T : CoherentTiltPair V Λ K κ Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf κ Kb),
    T.IsMatchedIdealPair O' Ob J Jb → T.IsConstantOnPolydiscs O' Ob J Jb →
    ∃ e : {R // R ∈ normalizedBlowup O' J ∧ (1 : K) ∉ pullback T.F.X T.F.π R} ≃ {R // R ∈ normalizedBlowup Ob Jb ∧ (1 : Kb) ∉ pullback T.Fb.X T.Fb.π R},
      (∀ P τP R Rb (hR : R ∈ normalizedBlowup O' J ∧ (1 : K) ∉ pullback T.F.X T.F.π R)
          (hRb : Rb ∈ normalizedBlowup Ob Jb ∧ (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb),
        T.Corresponds P τP → IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R → IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb → e ⟨R, hR⟩ = ⟨Rb, hRb⟩) ∧
      (∀ R₁ R₂, R₁.1 ≤ R₂.1 ↔ (e R₁).1 ≤ (e R₂).1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
