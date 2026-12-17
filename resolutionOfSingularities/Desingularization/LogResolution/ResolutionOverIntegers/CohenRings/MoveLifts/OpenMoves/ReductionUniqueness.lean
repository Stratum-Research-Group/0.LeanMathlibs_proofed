import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedUnitBallRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerSpanTransition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ReductionUniqueness

theorem sub_mem_span_untiltGenerator {k K : Type u} [CommRing k] [Field K] [Algebra k K] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
    {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {P : UntiltPoint Vp k K t}
    {j j' : c.S →+* WittVector p O} {τ₀ τ₀' : Fin c.n → O} (hCy : UntiltFieldIsValued Vp)
    (hL : IsChartLift c (AlgHom.id k K) P j τ₀) (hL' : IsChartLift c (AlgHom.id k K) P j' τ₀') (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) : j' s - j s ∈ Ideal.span {P.ξ} := by
  obtain ⟨h, he⟩ := hL.2.2 a s hs
  obtain ⟨h', he'⟩ := hL'.2.2 a s hs
  have := (hCy P.ξ P.dist).2.1
  rw [← Ideal.Quotient.eq]
  exact IsFractionRing.injective (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (he'.trans he.symm)

theorem teichmuller_dvd_monomial {Vp : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ) {ϖ : O} (h : Vp.v (∏ i, τ i ^ C.α i) ≤ Vp.v ϖ) :
    WittVector.teichmuller p ϖ ∣ j C.monomial := by
  obtain ⟨c, hc⟩ := Vp.dvd_of_le _ _ h
  refine (Dvd.intro _ (by rw [← map_mul, ← hc])).trans (b := WittVector.teichmuller p (∏ i, τ i ^ C.α i)) ?_
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, -, hw⟩ := hj.1 i hi
    rw [map_pow, map_pow, hw]
    exact pow_dvd_pow_of_dvd (Dvd.intro _ rfl) _
  · simp [C.α_zero i hi]

theorem span_untiltGenerator_eq_span_definingEquation {k K : Type u} [CommRing k] [Field K] [Algebra k K] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k} {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : PointSpace k K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : UntiltPoint Vp k K t}
    {j : c.S →+* WittVector p O} {τ₀ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ₀) : Ideal.span {P.ξ} = Ideal.span {j (c.C.definingEquation p)} :=
  SchwarzLemma.span_untiltGenerator_eq_of_isChartLift (K' := K) hL

theorem isNear_of_isChartLift {k K : Type u} [CommRing k] [Field K] [Algebra k K] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
    {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {P : UntiltPoint Vp k K t}
    {j j' : c.S →+* WittVector p O} {τ₀ τ₀' : Fin c.n → O} (hCy : UntiltFieldIsValued Vp)
    (hL : IsChartLift c (AlgHom.id k K) P j τ₀) (hL' : IsChartLift c (AlgHom.id k K) P j' τ₀') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j' := by
  have hsp' : Ideal.span {P.ξ} = Ideal.span {j' (c.C.definingEquation p)} := span_untiltGenerator_eq_span_definingEquation hL'
  obtain ⟨ϖ, h1, h2, h3⟩ : ∃ ϖ : O, Vp.v ϖ < 1 ∧ Vp.v (∏ i, τ₀ i ^ c.C.α i) ≤ Vp.v ϖ ∧
      Vp.v (∏ i, τ₀' i ^ c.C.α i) ≤ Vp.v ϖ := by
    rcases le_total (Vp.v (∏ i, τ₀ i ^ c.C.α i)) (Vp.v (∏ i, τ₀' i ^ c.C.α i)) with h | h
    exacts [⟨_, hL'.2.1.2.2, h, le_rfl⟩, ⟨_, hL.2.1.2.2, le_rfl, h⟩]
  refine ⟨ϖ, h1, fun s => ?_⟩
  obtain ⟨a, y, hy⟩ := (c.fch.modπ 1).1 s
  have h0 := sub_mem_span_untiltGenerator hCy hL hL' a (s - c.C.monomial ^ 1 * y) (by rw [map_sub, ← hy, sub_sub_cancel])
  rw [hsp', ← Ideal.Quotient.eq_zero_iff_mem] at h0
  obtain ⟨u, hu⟩ := teichmuller_dvd_monomial hL.2.1 h2
  obtain ⟨u', hu'⟩ := teichmuller_dvd_monomial hL'.2.1 h3
  refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ (u' * j' y - u * j y), ?_⟩
  simp only [pow_one, map_sub, map_mul, hu, hu', RingHom.comp_apply] at h0 ⊢
  linear_combination -h0

end ReductionUniqueness

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionUniqueness in
theorem reductionUniqueOfSubsetCoords (Vp : PerfectCompleteValuation p O) : ReductionUniqueOfSubsetCoords Vp := by
  intro k K _ _ _ mt t π U c P J r' j j' τ₀ τ₀' ξ ξe ρ ρ' hJ hAC hCy hL hL' hA hR hR'
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hsp' : Ideal.span {P.ξ} = Ideal.span {j' (c.C.definingEquation p)} := span_untiltGenerator_eq_span_definingEquation hL'
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j' := isNear_of_isChartLift hCy hL hL'
  have hdV : ∀ r, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' ≤ r := fun r => by
    refine le_trans (Finset.sup_le fun i _ => ?_) (zero_le : (0 : NNReal) ≤ r)
    have h0 : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (c.C.definingEquation p)) (j' (c.C.coord i) - j (c.C.coord i)) ≤ Vp.v 0 := by
      apply UntiltNormSpanBounds.untiltNorm_le_of_mem_span
      have hm : j' (c.C.coord i) - j (c.C.coord i) ∈ Ideal.span {j' (c.C.definingEquation p)} := by
        rw [← hsp']; exact sub_mem_span_untiltGenerator hCy hL hL' _ _ (c.hx i).symm
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hm
    rw [map_zero, nonpos_iff_eq_zero] at h0
    rw [h0, zero_div]
  have hπ : Vp.v (∏ i, τ₀ i ^ c.C.α i) = Vp.v (admissibleMonomial c.C ξ) := by
    unfold admissibleMonomial
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow]
    by_cases hi : i ∈ c.C.xs
    · rw [hA i hi]
    · rw [c.C.α_zero i hi, pow_zero, pow_zero]
  have hϖ1 : Vp.v (admissibleMonomial c.C ξ) < 1 := hπ ▸ hL.2.1.2.2
  obtain ⟨-, hRE⟩ := (nearIffReductionEq Vp c.n c.S hAC c.C j j' τ₀ τ₀' ξ (admissibleMonomial c.C ξ) hL.2.1 hL'.2.1 hA hπ.le hϖ1).mp
    ⟨hsc, hdV _⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (torsorDenominator p c.C J r'))
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 := hR.1 s
    have h2 := hR'.1 s
    simp only [RingHom.comp_apply]
    rw [h1, h2]
    exact (Ideal.Quotient.eq.mpr (hRE.1 s)).symm
  · rintro (i | e)
    · obtain ⟨l, hl, hρl⟩ := hR.2.1 i
      obtain ⟨l', hl', hρl'⟩ := hR'.2.1 i
      show ρ (torsorVar p c.C J r' (Sum.inl i)) = ρ' (torsorVar p c.C J r' (Sum.inl i))
      rw [hρl, hρl', Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hxs : i.1 ∈ c.C.xs := hJ i.2
      obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hRE.2 i.1 hxs)
      have hx : WittVector.constantCoeff (j (c.C.coord i.1)) ≠ 0 := by
        obtain ⟨w, hw, hjw⟩ := hL.2.1.1 i.1 hxs
        have hτ : τ₀ i.1 ≠ 0 := by
          intro h0
          apply hL.2.1.2.1
          apply Finset.prod_eq_zero (Finset.mem_univ i.1)
          rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp (c.C.α_pos i.1 hxs))]
        rw [hjw, map_mul]
        refine mul_ne_zero ?_ (hw.map _).ne_zero
        simpa [WittVector.constantCoeff_apply] using hτ
      refine ⟨l' * m, mul_right_cancel₀ hx ?_⟩
      linear_combination hl - hl' - l' * hm
    · show ρ (torsorVar p c.C J r' (Sum.inr e)) = ρ' (torsorVar p c.C J r' (Sum.inr e))
      rw [hR.2.2 e, hR'.2.2 e]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
