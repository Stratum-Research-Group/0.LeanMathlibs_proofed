import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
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

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis.OpensCorrespond {V : PerfectCompleteValuation p O} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace kb Kb) :
    Prop :=
  IsOpenSubspace O' T.F.X ∧ IsOpenSubspace Ob T.Fb.X ∧
  ∀ P τP R Rb, T.Corresponds P τP → IsCenterOfUntiltPointIn T.F.X P R → IsCenterOfTiltPointIn T.Fb.X τP Rb → (R ∈ O' ↔ Rb ∈ Ob)
end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (T : TiltPairWithChartBasis V Λ K kb Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace kb Kb) (G : UntiltPoint V Λ K t → ℝ)
    (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ), T.OpensCorrespond O' Ob →
    (∀ P τP, T.Corresponds P τP → Gb τP = G P) →
    (∀ P r, T.IsUniformizerNorm P r → r ^ M ≤ G P ∧ G P ≤ 1) →
    (∀ P Q r, T.IsUniformizerNorm P r → T.InClosedBall P Q r → G Q = G P) →
    (T.IsRationalIdealNormOnFrame O' G ↔ T.IsRationalIdealNormOnTilt Ob Gb)

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis.IsMatchedIdealPair {V : PerfectCompleteValuation p O} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj)
    (O' : PointSpace Λ K) (Ob : PointSpace kb Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf kb Kb) : Prop :=
  T.OpensCorrespond O' Ob ∧ IsCoherentIdeal O' J ∧ IsCosupportedIn O' J (pullback T.F.X T.F.π) ∧ IsCoherentIdeal Ob Jb ∧ IsCosupportedIn Ob Jb (pullback T.Fb.X T.Fb.π) ∧
  (∀ P τP w wb, T.Corresponds P τP → P.LiesOver w → τP.LiesOver wb → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' → idealNorm O' J w = idealNorm Ob Jb wb)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
