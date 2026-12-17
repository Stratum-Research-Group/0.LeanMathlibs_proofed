import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CompletionTiltPair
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

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsReductionCompatible {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (_V : PerfectCompleteValuation p O) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) : Prop :=
  ∀ a : Λ, D.e1 (algebraMap Λ D.R a) = Ideal.Quotient.mk _ (algebraMap kb D.Rb (red a))

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithReduction (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {m : ℕ} (t : Fin m → Λ) (jj : ℕ)
    extends CompletionTiltPair V Λ K kb Kb t jj where
  red : Λ →+* kb
  red_onto : Function.Surjective red
  compat : ∀ D ∈ ch, IsReductionCompatible V red D

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field kb]
    [CharP kb p] [Field Kb] [Algebra kb Kb] {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ),
    Function.Surjective red → IsReductionCompatible V red D →
    (∀ P τP, D.Corresponds V P τP → Gb τP = G P) →
    (∀ P j, D.IsChartLift V P j →
      (untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ^ M ≤ G P ∧ G P ≤ 1) →
    (∀ P P' j j', D.IsChartLift V P j → D.IsChartLift V P' j' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V D.C j j' →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V D.C j j' ≤ untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) → G P = G P') →
    ((∃ (d : ℕ) (T : Finset D.R), 0 < d ∧ ∀ P j, D.IsChartLift V P j → G P ^ d = ⨆ f ∈ T, P.seminorm (f : K)) ↔
     (∃ (d : ℕ) (Tb : Finset D.Rb), 0 < d ∧ ∀ τP τ, D.IsChartForm V τP τ → Gb τP ^ d = ⨆ f ∈ Tb, τP.seminorm (f : Kb)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
