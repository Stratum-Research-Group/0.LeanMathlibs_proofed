import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscConstancyPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [CommRing kb]
  [Field Kb] [Algebra kb Kb] {m : ℕ} {t : Fin m → Λ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair.IdealNormLocallyConstantOfCompletedRadius {V : PerfectCompleteValuation p O} {jj : ℕ} (T : CompletionTiltPair V Λ Kh kb Kb t jj) (ι : K →ₐ[Λ] Kh)
    (Th : Kh) (O' : PointSpace Λ Kh) (J : IdealSheaf Λ Kh) : Prop :=
  (∀ D ∈ T.ch, ∀ (P Q : UntiltPoint V Λ Kh t) (j j' : D.S →+* WittVector p O) (w w' : LocalSeminorm Λ Kh),
    D.IsChartLift V P j → D.IsChartLift V Q j' →
    P.LiesOver w → Q.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' →
    InOpenPolydiscUntilt (V := V) D.C j j' (fun _ => P.seminorm Th) → idealNorm O' J w' = idealNorm O' J w) ∧
  (∀ (P Q : UntiltPoint V Λ Kh t) (w w' : LocalSeminorm Λ Kh), P.ξ = Q.ξ → (∀ x : K, ι x ∈ P.R ↔ ι x ∈ Q.R) →
    (∀ (x : K) (hP : ι x ∈ P.R) (hQ : ι x ∈ Q.R), HEq (P.η ⟨ι x, hP⟩) (Q.η ⟨ι x, hQ⟩)) →
    P.LiesOver w → Q.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' → w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' → idealNorm O' J w' = idealNorm O' J w)
end

def ExistsUntiltPolydiscOfCompletedRadius (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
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
    IsCoherentIdeal O' J → T.IdealNormLocallyConstantOfCompletedRadius ι Th O' J →
    ∃ I : Finset (Fin D.n), 2 * I.card + 1 ≤ r₀ ∧
      ∀ (P Q : UntiltPoint V Λ Kh t) (j j' : D.S →+* WittVector p O) (w w' : LocalSeminorm Λ Kh),
        D.IsChartLift V P j → D.IsChartLift V Q j' →
        P.LiesOver w → Q.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' →
        InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
        idealNorm O' J w' = idealNorm O' J w

def IsConstantOnPolydiscsOfCompletedRadius (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kh Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh]
    [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] (jj r : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
    (T : CoherentTiltPair V Λ Kh kb Kb t (jj + r)) (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (Th : Kh) (r₀ : ℕ)
    (O' : PointSpace Λ Kh) (Ob : PointSpace kb Kb) (J : IdealSheaf Λ Kh) (Jb : IdealSheaf kb Kb),
    (∀ D ∈ T.ch, ∃ (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (x : Fin D.n → D.R) (γ : Fin D.n → ℕ),
      IsHomogeneousZariskiChart F zc ∧ IsProductDoubleChartOver F T.F.G ι X D zc ∧ 1 ≤ r₀ ∧ (Nontrivial D.S → 4 * zc.n + 1 ≤ r₀) ∧
      (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) ∧ (∀ l, D.C.α l = r₀ * γ l) ∧
      ∃ u : D.R, IsUnit u ∧ Th = (u : Kh) * ∏ l, ((x l : D.R) : Kh) ^ γ l) →
    T.IsMatchedIdealPair O' Ob J Jb → T.IdealNormLocallyConstantOfCompletedRadius ι Th O' J → T.IsConstantOnPolydiscs O' Ob J Jb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
