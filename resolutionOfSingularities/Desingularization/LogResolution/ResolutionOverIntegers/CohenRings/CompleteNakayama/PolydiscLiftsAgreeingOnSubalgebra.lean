import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.IdealNormConstantOnPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsPolydiscLiftAgreeingOnBase (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kh Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh]
    [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] (jj r : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
    (T : TiltPairWithChartBasis V Λ Kh kb Kb t (jj + r)) (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (Th : Kh) (r₀ : ℕ)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (x : Fin D.n → D.R) (γ : Fin D.n → ℕ),
    D ∈ T.ch → IsHomogeneousZariskiChart F zc → IsProductDoubleChartOver F T.F.G ι X D zc → 4 * zc.n + 1 ≤ r₀ →
    (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) → (∀ l, D.C.α l = r₀ * γ l) →
    (∃ u : D.R, IsUnit u ∧ Th = (u : Kh) * ∏ l, ((x l : D.R) : Kh) ^ γ l) →
    ∃ I : Finset (Fin D.n), 2 * I.card + 1 ≤ r₀ ∧
      ∀ (P Q : UntiltPoint V Λ Kh t) (j j' : D.S →+* WittVector p O), D.IsChartLift V P j → D.IsChartLift V Q j' → Q.R ∈ spec D.R →
        InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
        ∃ (P'' : UntiltPoint V Λ Kh t) (j'' : D.S →+* WittVector p O), D.IsChartLift V P'' j'' ∧ P''.R ∈ spec D.R ∧
          InOpenPolydiscUntilt (V := V) D.C j j'' (fun _ => P.seminorm Th) ∧ P''.ξ = Q.ξ ∧
          (∀ y : K, ι y ∈ P''.R ↔ ι y ∈ Q.R) ∧
          (∀ (y : K) (h1 : ι y ∈ P''.R) (h2 : ι y ∈ Q.R), HEq (P''.η ⟨ι y, h1⟩) (Q.η ⟨ι y, h2⟩))

def ExistsPolydiscLiftAgreeingOnSubalgebra (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kh Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh]
    [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] (jj r : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
    (T : TiltPairWithChartBasis V Λ Kh kb Kb t (jj + r)) (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (Th : Kh) (r₀ : ℕ)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (x : Fin D.n → D.R) (γ : Fin D.n → ℕ),
    D ∈ T.ch → IsHomogeneousZariskiChart F zc → IsProductDoubleChartOver F T.F.G ι X D zc → 4 * zc.n + 1 ≤ r₀ →
    (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) → (∀ l, D.C.α l = r₀ * γ l) →
    (∃ u : D.R, IsUnit u ∧ Th = (u : Kh) * ∏ l, ((x l : D.R) : Kh) ^ γ l) →
    ∃ I : Finset (Fin D.n), 2 * I.card + 1 ≤ r₀ ∧
      ∀ (P Q : UntiltPoint V Λ Kh t) (j j' : D.S →+* WittVector p O), D.IsChartLift V P j → D.IsChartLift V Q j' → Q.R ∈ spec D.R →
        InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
        ∃ (P'' : UntiltPoint V Λ Kh t) (j'' : D.S →+* WittVector p O), D.IsChartLift V P'' j'' ∧ P''.R ∈ spec D.R ∧
          InOpenPolydiscUntilt (V := V) D.C j j'' (fun _ => P.seminorm Th) ∧ P''.ξ = Q.ξ ∧
          (∀ a ∈ zc.A, ∀ (h1 : ι a ∈ P''.R) (h2 : ι a ∈ Q.R), HEq (P''.η ⟨ι a, h1⟩) (Q.η ⟨ι a, h2⟩))

def ExistsPolydiscPointAgreeingOnSubalgebra (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kh Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh]
    [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] (jj r : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
    (T : TiltPairWithChartBasis V Λ Kh kb Kb t (jj + r)) (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (Th : Kh) (r₀ : ℕ)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (x : Fin D.n → D.R) (γ : Fin D.n → ℕ),
    D ∈ T.ch → IsHomogeneousZariskiChart F zc → IsProductDoubleChartOver F T.F.G ι X D zc → 4 * zc.n + 1 ≤ r₀ →
    (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) → (∀ l, D.C.α l = r₀ * γ l) →
    (∃ u : D.R, IsUnit u ∧ Th = (u : Kh) * ∏ l, ((x l : D.R) : Kh) ^ γ l) →
    ∃ I : Finset (Fin D.n), 2 * I.card + 1 ≤ r₀ ∧
      ∀ (P Q : UntiltPoint V Λ Kh t) (j j' : D.S →+* WittVector p O), D.IsChartLift V P j → D.IsChartLift V Q j' → Q.R ∈ spec D.R →
        InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
        ∃ P'' : UntiltPoint V Λ Kh t, P''.ξ = Q.ξ ∧ P''.R ∈ spec D.R ∧ (∀ z : D.R, (z : Kh) ∈ P''.R) ∧
          (∀ a ∈ zc.A, ∀ (h1 : ι a ∈ P''.R) (h2 : ι a ∈ Q.R), HEq (P''.η ⟨ι a, h1⟩) (Q.η ⟨ι a, h2⟩)) ∧
          (∀ z : D.R, P''.seminorm (z : Kh) ≤ 1) ∧ 0 < P''.seminorm ((D.πR : D.R) : Kh) ∧ P''.seminorm ((D.πR : D.R) : Kh) < 1 ∧
          (∃ ϖ : O, V.v ϖ < 1 ∧ ∀ (z : D.R) (s : D.S) (h : (z : Kh) ∈ P''.R), Ideal.Quotient.mk _ s = D.ι z →
            ∃ a : WittVector p O, P''.η ⟨z, h⟩ = algebraMap (UntiltRing V P''.ξ) (UntiltField V P''.ξ) (Ideal.Quotient.mk _ a) ∧
              untiltNorm V P''.ξ (a - j s) ≤ V.v ϖ) ∧
          (∀ (l : Fin D.n) (z : D.R) (h : (z : Kh) ∈ P''.R), D.ι z = Ideal.Quotient.mk _ (D.C.coord l) →
            (untiltFieldNorm V P''.ξ (P''.η ⟨z, h⟩ - algebraMap (UntiltRing V P''.ξ) (UntiltField V P''.ξ) (Ideal.Quotient.mk _ (j (D.C.coord l)))) : ℝ) <
              P.seminorm Th * untiltNorm V P''.ξ (j (D.C.logFactor l)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
