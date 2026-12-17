import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletedRadiusPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IdealNormConstantOnPolydisc (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kh Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh]
    [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] (jj r : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
    (T : TiltPairWithChartBasis V Λ Kh kb Kb t (jj + r)) (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (Th : Kh) (r₀ : ℕ)
    (O' : PointSpace Λ Kh) (J : IdealSheaf Λ Kh) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (x : Fin D.n → D.R) (γ : Fin D.n → ℕ),
    D ∈ T.ch → IsHomogeneousZariskiChart F zc → IsProductDoubleChartOver F T.F.G ι X D zc → 1 ≤ r₀ → (Nontrivial D.S → 4 * zc.n + 1 ≤ r₀) →
    (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) → (∀ l, D.C.α l = r₀ * γ l) →
    (∃ u : D.R, IsUnit u ∧ Th = (u : Kh) * ∏ l, ((x l : D.R) : Kh) ^ γ l) →
    IsOpenSubspace O' T.F.X → IsCoherentIdeal O' J → T.IdealNormLocallyConstantOfCompletedRadius ι Th O' J →
    ∃ I : Finset (Fin D.n), 2 * I.card + 1 ≤ r₀ ∧
      ∀ (P Q : UntiltPoint V Λ Kh t) (j j' : D.S →+* WittVector p O) (w w' : LocalSeminorm Λ Kh), D.IsChartLift V P j → D.IsChartLift V Q j' →
        P.LiesOver w → Q.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' →
        InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
        idealNorm O' J w' = idealNorm O' J w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
