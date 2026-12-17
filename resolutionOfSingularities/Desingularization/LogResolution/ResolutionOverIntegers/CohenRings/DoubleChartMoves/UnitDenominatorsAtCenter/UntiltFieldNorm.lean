import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltUniformizerMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {mt : ℕ} {t : Fin mt → Λ}

theorem untiltFieldNorm_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltFieldNorm V ξ 1 = 1 := by
  rw [← map_one (algebraMap (UntiltRing V ξ) (UntiltField V ξ)),
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V ξ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ,
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one V ξ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ]

theorem untiltFieldNorm_le_one_of_isChartLift (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (hL : D.IsChartLift V P j) (x : D.R) : ∃ h : (x : K) ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨x, h⟩) ≤ 1 := by
  obtain ⟨hsub, -, -, -, hη⟩ := hL
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  refine ⟨hsub x, ?_⟩
  rw [hη x s hs, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V _ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) P.dist]
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_le_one V _ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) P.dist _

theorem untiltFieldNorm_eq_one_of_isUnit (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (τ : D.S →+* O) (φ : D.Rb →+* O) (hL : D.IsChartLift V P j) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V D.C j τ)
    (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ)
    (hϖ1 : V.v (φ D.πRb) < 1) (x : D.R) (b : D.Rb) (s s' : D.S) (hs : D.ι x = Ideal.Quotient.mk _ s)
    (hs' : D.ιb b = Ideal.Quotient.mk _ s')
    (hss : s - s' ∈ Ideal.span ({(p : D.S), ∏ i, D.C.coord i ^ D.C.α i} : Set D.S)) (hu : IsUnit (φ b)) :
    ∃ h : (x : K) ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨x, h⟩) = 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hc, hb, hp⟩ := span_eq_and_sub_teichmuller_mem_and_p_mem V D P j τ φ hL hC hτ
  obtain ⟨hsub, -, -, -, hη⟩ := hL
  refine ⟨hsub x, ?_⟩
  rw [hη x s hs.symm, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V _ hN P.dist,
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V _ hN P.dist]
  have hq := teichmullerModIdeal_eq_of_sub_mem_span D φ τ hτ _ hp (Ideal.subset_span (Set.mem_insert _ _)) b s s' hs' hss
  have hmem : j s - WittVector.teichmuller p (φ b) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) := by
    rw [← Ideal.Quotient.eq, ← teichmullerModIdeal_apply _ hp, ← hq, teichmullerModIdeal_apply, Ideal.Quotient.eq]
    exact hb s
  have hN' := hN P.ξ P.dist
  have h1 : untiltNorm V P.ξ (j s - WittVector.teichmuller p (φ b)) <
      untiltNorm V P.ξ (WittVector.teichmuller p (φ b)) := by
    rw [hN'.1, TiltChartDomination.v_eq_one_of_isUnit V hu]
    exact lt_of_le_of_lt ((hN'.2.2.2.1 _ _).2 hmem) hϖ1
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_add_eq_of_lt V P.dist h1
  rw [sub_add_cancel] at h2
  rw [h2, hN'.1, TiltChartDomination.v_eq_one_of_isUnit V hu]

theorem untiltFieldNorm_le_one_on_adjoinInverse (V : PerfectCompleteValuation p O) (P : UntiltPoint V Λ K t) (AA : Subalgebra Λ K) (g : K)
    (hAA : ∀ a ∈ AA, ∃ h : a ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨a, h⟩) ≤ 1)
    (hg : ∃ h : g ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨g, h⟩) = 1) :
    ∀ y ∈ adjoinInverse AA g, ∃ h : y ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨y, h⟩) ≤ 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hgR, hg1⟩ := hg
  have hginv : ∃ h : g⁻¹ ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨g⁻¹, h⟩) ≤ 1 := by
    have hne : P.η ⟨g, hgR⟩ ≠ 0 := by
      intro h0
      rw [h0, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_eq_zero_iff V _ hN P.dist 0).2 rfl] at hg1
      exact zero_ne_one hg1
    have hU : IsUnitIn P.R g := by
      by_contra hc
      exact hne ((P.ker ⟨g, hgR⟩).2 hc)
    refine ⟨hU.2.2, le_of_eq ?_⟩
    have hmul : P.η ⟨g, hgR⟩ * P.η ⟨g⁻¹, hU.2.2⟩ = 1 := by
      rw [← map_mul, ← map_one P.η]
      congr 1
      exact Subtype.ext (by simp [hU.2.1])
    have := congrArg (untiltFieldNorm V P.ξ) hmul
    rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_mul V _ hN P.dist, hg1, one_mul, untiltFieldNorm_one V P.dist] at this
    exact this
  intro y hy
  unfold adjoinInverse at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hAA x hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hginv
  | algebraMap r => exact hAA _ (AA.algebraMap_mem r)
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨P.R.add_mem hx1 hy1, ?_⟩
    have e : P.η ⟨x + y, P.R.add_mem hx1 hy1⟩ = P.η ⟨x, hx1⟩ + P.η ⟨y, hy1⟩ := by
      rw [← map_add]; rfl
    rw [e]
    exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_add_le_max V _ hN P.dist _ _).trans (max_le hx2 hy2)
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨P.R.mul_mem hx1 hy1, ?_⟩
    have e : P.η ⟨x * y, P.R.mul_mem hx1 hy1⟩ = P.η ⟨x, hx1⟩ * P.η ⟨y, hy1⟩ := by
      rw [← map_mul]; rfl
    rw [e, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_mul V _ hN P.dist]
    exact mul_le_one' hx2 hy2

theorem untiltFieldNorm_uniformizer_pos_lt_one (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (hL : D.IsChartLift V P j) :
    ∃ h : ((D.πR : D.R) : K) ∈ P.R, 0 < untiltFieldNorm V P.ξ (P.η ⟨_, h⟩) ∧ untiltFieldNorm V P.ξ (P.η ⟨_, h⟩) < 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hsub, ⟨τ₀, hlift⟩, -, -, hη⟩ := hL
  refine ⟨hsub _, ?_⟩
  rw [hη D.πR _ D.hπ.symm, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V _ hN P.dist,
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V _ hN P.dist]
  have key : untiltNorm V P.ξ (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (∏ i, τ₀ i ^ D.C.α i) := by
    change Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom V P.ξ P.dist (j (∏ i, D.C.coord i ^ D.C.α i)) = _
    rw [map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_pow, map_pow, map_pow]
    by_cases hi : i ∈ D.C.xs
    · obtain ⟨w, hw, he⟩ := hlift.1 i hi
      congr 1
      change untiltNorm V P.ξ (j (D.C.coord i)) = _
      rw [he, (hN P.ξ P.dist).2.1, (hN P.ξ P.dist).1,
        (hN P.ξ P.dist).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
    · rw [D.C.α_zero i hi, pow_zero, pow_zero]
  rw [StrictLogChart.monomial, key]
  refine ⟨?_, hlift.2.2⟩
  rw [pos_iff_ne_zero]
  intro h0
  exact hlift.2.1 (V.eq_zero _ h0)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift
