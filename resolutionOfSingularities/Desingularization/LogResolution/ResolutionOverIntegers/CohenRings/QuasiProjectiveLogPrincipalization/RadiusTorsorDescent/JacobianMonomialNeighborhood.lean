import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.DistinguishedElementNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization (IsJacobianElement)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianMonomialNeighborhood
section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem norm_neg_of_isDistinguished {ξ : WittVector p O} (hd : IsDistinguished Vp ξ) (x : WittVector p O) : untiltNorm Vp ξ (-x) = untiltNorm Vp ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

set_option maxHeartbeats 1600000 in
theorem jacobianMonomialNeighborhood_of_ballCoordinates (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (h5 : BallCoordinatesExistWithDistinguishedRelation Vp t F) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianNormMonomialNearPoint Vp κ red s t φ F := by
  intro hAC _ hCy _ hBig hB _ V W hVs hWs hWV c c' h L D R' hR'W hR'c hR'Z hA hσ hJ
  classical
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hBs : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hVT : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB
  have hC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB
  obtain ⟨N, hN⟩ := JacobianNorm.exists_boundaryGenerator_pow_le_norm_jacobian Vp hAC hB hRk F h5 hVs hWs hWV c c' h L D R' hR'W hR'c hR'Z hA hσ hJ
  set g' : K := ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) with hg'
  obtain ⟨r, y, hry⟩ := (c'.fch.modπ (N + 1)).1 D
  set a : K := ((r : c'.A) : K) with ha
  obtain ⟨⟨W1, hW1m, hWW1⟩, -, -, -⟩ := id hWs
  have hgR : ∀ R'' ∈ spec c'.A, g' ∈ R'' := fun R'' hR'' =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'' (Subtype.property _)
  have haR : ∀ R'' ∈ spec c'.A, a ∈ R'' := fun R'' hR'' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'' r.2
  have hg1 : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ R'' ∈ spec c'.A, IsCenter P R'' → P.seminorm g' < 1 := by
    intro P hP R'' hR'' hc
    obtain ⟨⟨-, -, -, hlt⟩, -⟩ := id hP
    have h1 := JacobianElements.one_not_mem_pullback_of_isCenter F hM hW1m P hlt (hWW1.1 (c'.sub hR'')) hc
    have hpi : pullback F.X F.π R'' = spanIn R'' {g'} := c'.pi R'' hR''
    have hgπ : g' ∈ pullback F.X F.π R'' := by rw [hpi]; exact Submodule.subset_span rfl
    exact (hc.2 g' (hgR R'' hR'')).2.2 fun hu => h1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.one_mem_spanIn_of_isUnitIn hgπ hu)
  have hg0 : ∀ P : UntiltPoint Vp Λ K t, 0 ≤ P.seminorm g' := fun P => (UntiltPointSubalgebra.toLocalSeminorm hCy P).nonneg g'
  have hpow : ∀ (P : UntiltPoint Vp Λ K t) (R'' : Subalgebra Λ K), R'' ∈ spec c'.A → IsCenter P R'' →
      P.seminorm (g' ^ N) = P.seminorm g' ^ N := fun P R'' hR'' hc =>
    JacobianNorm.toFun_pow (UntiltPointSubalgebra.toLocalSeminorm hCy P) (hc.1 (hgR R'' hR'')) N
  have hatR' : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, IsCenter P R' → ∀ (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
      IsChartLift c' (AlgHom.id Λ K) P j' τ' → 0 < P.seminorm (g' ^ N) ∧ P.seminorm (g' ^ N) ≤ P.seminorm a := by
    intro P hP hc j' τ' hj
    obtain ⟨hpos, hle⟩ := hN P hP hc j' τ' hj
    have hd : IsDistinguished Vp (j' (c'.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c'.n c'.S c'.C j' τ' hj.2.1
    obtain ⟨x, hx1, hx2⟩ := exists_norm_eq_and_norm_sub_le_of_mk_sub_eq Vp hj D r N y hry
    have e := norm_eq_of_norm_sub_le_pow_succ Vp hd x (j' D) (hg0 P) (hg1 P hP R' hR'c hc)
      (by rw [← neg_sub, norm_neg_of_isDistinguished Vp hd]; exact hx2) (by rw [← hpow P R' hR'c hc]; exact hle)
    refine ⟨hpos, ?_⟩
    rw [← hx1, e]; exact hle
  obtain ⟨⟨w₀, -, hw₀R, hw₀c⟩, -⟩ := hM.surj hW1m (hWW1.1 hR'W)
  obtain ⟨P₀, -, hP₀, hc₀⟩ := JacobianNorm.exists_untiltPoint_mem_boundaryPoints_liesOver Vp hPt hM F hBig hWs hR'W hR'Z w₀ hw₀R hw₀c
  obtain ⟨j₀, τ₀, hj₀⟩ := ChartLiftsOfBoundaryPoints.exists_isChartLift_of_mem_boundaryPoints Vp F Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hM hWs P₀ hP₀ R' hR'W hc₀ c' hR'c
  have ha0 : a ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := hatR' P₀ hP₀ hc₀ j₀ τ₀ hj₀
    rw [h0, JacobianNorm.seminorm_zero P₀] at h2
    linarith
  have hicl : g' ^ N ∈ idealIntegralClosure R' {a} := by
    refine (hVT.test ⟨c'.A, c'.chart, hR'c⟩ (Set.finite_singleton a) ⟨a, rfl, ha0⟩).2 fun w hwR hwc => ?_
    obtain ⟨P, hPo, hP, hcP⟩ := JacobianNorm.exists_untiltPoint_mem_boundaryPoints_liesOver Vp hPt hM F hBig hWs hR'W hR'Z w hwR hwc
    obtain ⟨j', τ', hj⟩ := ChartLiftsOfBoundaryPoints.exists_isChartLift_of_mem_boundaryPoints Vp F Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hM hWs P hP R' hR'W hcP c' hR'c
    refine ⟨a, rfl, ?_⟩
    rw [hPo.2, hPo.2]
    exact (hatR' P hP hcP j' τ' hj).2
  have hnorm : IsNormal R' := by
    obtain ⟨s1, hs1, hW1⟩ := hW1m
    have h2 := hWW1.1 hR'W
    rw [hW1] at h2
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.isNormal_of_mem_normalizedBlowup hBs h2
  obtain ⟨-, k, hk⟩ := hC.sub hnorm (Set.singleton_subset_iff.2 (haR R' hR'c)) hicl
  have hmono : a ∈ boundaryMonoid (frameBoundaryIdeal F) R' := by
    refine ⟨haR R' hR'c, ha0, fun x hx => ?_⟩
    have hx' : x ∈ spanIn R' {g'} := by
      have e := c'.pi R' hR'c
      have hx2 : x ∈ frameBoundaryIdeal F R' := hx
      rw [e] at hx2; exact hx2
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 (show x ∈ Submodule.span R' {g'} from hx')
    have hxr : q • g' = (q : K) * g' := Subalgebra.smul_def q g'
    refine ⟨by rw [hxr]; exact mul_mem q.2 (hgR R' hR'c), N * k, ?_⟩
    have e2 : (q • g') ^ (N * k) = (q : K) ^ (N * k) * (g' ^ N) ^ k := by
      rw [hxr, mul_pow, pow_mul g']
    rw [e2]
    have := Submodule.smul_mem (Submodule.span R' ({a} : Set K)) (⟨(q : K) ^ (N * k), pow_mem q.2 _⟩ : R') hk
    rwa [Subalgebra.smul_def] at this
  obtain ⟨d, hdA, hdU, hsp⟩ := exists_denominator_mem_integralClosure_on_basicOpen hC hR'c hicl
  refine ⟨a, r.2, d, hdA, hdU, hmono, fun R'' hR'' hdU'' P hP hc j' τ' hj => ?_⟩
  have hd : IsDistinguished Vp (j' (c'.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c'.n c'.S c'.C j' τ' hj.2.1
  have hle : P.seminorm (g' ^ N) ≤ P.seminorm a :=
    hC.norm (w := UntiltPointSubalgebra.toLocalSeminorm hCy P) hc (Set.singleton_subset_iff.2 (hc.1 (haR R'' hR'')))
      (hc.1 (pow_mem (hgR R'' hR'') N)) (hsp R'' hR'' hdU'') ((UntiltPointSubalgebra.toLocalSeminorm hCy P).nonneg a)
      (fun z hz => le_of_eq (congrArg _ (Set.mem_singleton_iff.1 hz)))
  obtain ⟨x, hx1, hx2⟩ := exists_norm_eq_and_norm_sub_le_of_mk_sub_eq Vp hj D r N y hry
  have e := norm_eq_of_norm_sub_le_pow_succ Vp hd (j' D) x (hg0 P) (hg1 P hP R'' hR'' hc) hx2
    (by rw [hx1, ← hpow P R'' hR'' hc]; exact hle)
  rw [e, hx1]
end
end JacobianMonomialNeighborhood
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
