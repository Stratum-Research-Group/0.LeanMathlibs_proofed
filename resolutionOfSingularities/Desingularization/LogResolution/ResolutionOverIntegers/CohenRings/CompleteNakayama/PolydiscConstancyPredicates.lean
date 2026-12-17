import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CompletionTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormFunctionTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CoherentTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def TiltPolydiscConstOfUntiltPolydiscConst (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (Kh Kb : Type u) [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (T : TiltPairWithChartBasis V Λ Kh kb Kb t jj) (O' : PointSpace Λ Kh) (Ob : PointSpace kb Kb) (J : IdealSheaf Λ Kh) (Jb : IdealSheaf kb Kb),
    T.IsMatchedIdealPair O' Ob J Jb →
    ∀ D ∈ T.ch, ∀ (r₀ : ℕ) (γ : Fin D.n → ℕ) (I : Finset (Fin D.n)), 2 * I.card + 1 ≤ r₀ →
      (∀ i, D.C.α i = r₀ * γ i) →
      (∀ (P Q : UntiltPoint V Λ Kh t) (j j' : D.S →+* WittVector p O) (w w' : LocalSeminorm Λ Kh), D.IsChartLift V P j → D.IsChartLift V Q j' →
        P.LiesOver w → Q.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' →
        InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
        idealNorm O' J w' = idealNorm O' J w) →
      ∀ (τP τQ : TiltPoint V kb Kb) (τ τ' : D.S →+* O) (w w' : LocalSeminorm kb Kb), D.IsChartForm V τP τ → D.IsChartForm V τQ τ' →
        τP.LiesOver w → τQ.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob →
        InOpenPolydiscTilt (V := V) D.C τ τ' (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
        idealNorm Ob Jb w' = idealNorm Ob Jb w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
