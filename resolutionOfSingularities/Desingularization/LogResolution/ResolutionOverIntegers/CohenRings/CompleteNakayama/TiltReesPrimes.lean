import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionOnPolydisc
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

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesPrimesEqOfMaxNormConstOnPolydisc (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (Tb : Finset Kb) (ρ : Fin D.n → ℝ) (τP : TiltPoint V kb Kb) (τ : D.S →+* O),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → (∀ f ∈ Tb, f ∈ D.Rb) → (∃ f ∈ Tb, f ≠ 0) → D.IsChartForm V τP τ → (∀ i, 0 < ρ i ∧ ρ i ≤ 1) →
    (∀ τQ τ', D.IsChartForm V τQ τ' → InOpenPolydiscTilt (V := V) D.C τ τ' ρ → tiltMaxNorm τQ Tb = tiltMaxNorm τP Tb) →
    ∀ τQ τ', D.IsChartForm V τQ τ' → InOpenPolydiscTilt (V := V) D.C τ τ' ρ → TiltReesCondition D.Rb Tb τP τQ ∧ TiltReesCondition D.Rb Tb τQ τP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
