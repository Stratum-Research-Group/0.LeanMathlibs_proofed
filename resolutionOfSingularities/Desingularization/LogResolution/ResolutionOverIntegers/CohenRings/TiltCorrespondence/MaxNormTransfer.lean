import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChart.IsChartLift (V : PerfectCompleteValuation p O) (D : DoubleChart (p := p) Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O) : Prop :=
  ∃ h : ∀ s, (D.ι s : K) ∈ P.R,
    (∃ τ₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀) ∧ IsDistinguished V (j (D.C.definingEquation p)) ∧
    Ideal.span {j (D.C.definingEquation p)} = Ideal.span {P.ξ} ∧
    ∀ s, P.η ⟨(D.ι s : K), h s⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChart.IsChartTilt (V : PerfectCompleteValuation p O) (D : DoubleChart (p := p) Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O) : Prop :=
  ∃ h : ∀ s, (D.ιb s : Kb) ∈ τP.R,
    IsTiltPoint V D.C τ ∧ ∀ s, τP.η ⟨(D.ιb s : Kb), h s⟩ = algebraMap O (FractionRing O) (τ s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChart.PointsCorrespond (V : PerfectCompleteValuation p O) (D : DoubleChart (p := p) Λ K kb Kb) (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb) : Prop :=
  ∃ (j : D.S →+* WittVector p O) (τ : D.S →+* O), D.IsChartLift V P j ∧ D.IsChartTilt V τP τ ∧ Corresponds V D.C j τ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
