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
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart.IsChartLift (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O) : Prop :=
  ∃ h : ∀ x : D.R, (x : K) ∈ P.R,
    (∃ τ₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀) ∧ IsDistinguished V (j (D.C.definingEquation p)) ∧
    Ideal.span {j (D.C.definingEquation p)} = Ideal.span {P.ξ} ∧
    ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      P.η ⟨(x : K), h x⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart.IsChartForm (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb)
    (τ : D.S →+* O) : Prop :=
  ∃ h : ∀ x : D.Rb, (x : Kb) ∈ τP.R,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V D.C τ ∧ ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      τP.η ⟨(x : Kb), h x⟩ = algebraMap O (FractionRing O) (τ s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart.Corresponds (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) : Prop :=
  ∃ (j : D.S →+* WittVector p O) (τ : D.S →+* O), D.IsChartLift V P j ∧ D.IsChartForm V τP τ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V D.C j τ
end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field κ]
    [CharP κ p] [Field Kb] [Algebra κ Kb] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀ → IsDistinguished V (j (D.C.definingEquation p)) →
    ∃ P : UntiltPoint V Λ K t, D.IsChartLift V P j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLiftOfBoundaryParameters (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field κ]
    [CharP κ p] [Field Kb] [Algebra κ Kb] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀ → IsDistinguished V (j (D.C.definingEquation p)) →
    ∃ P : UntiltPoint V Λ K t, D.IsChartLift V P j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb]
    [Algebra κ Kb] : Prop :=
  ∀ (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (τ : D.S →+* O),
    IsTiltPoint V D.C τ → ∃ τP : TiltPoint V κ Kb, D.IsChartForm V τP τ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
