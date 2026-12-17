import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltPairCorrespondenceTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormSpanCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormDefiningEquation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem coord_eq_and_tiltUniformlyNear_of_isChartForm (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (xb : Fin D.n → D.Rb)
    (hxb : ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l)) {τP : TiltPoint Vp kb Kb} {τ₁ τ₂ : D.S →+* O}
    (h₁ : D.IsChartForm Vp τP τ₁) (h₂ : D.IsChartForm Vp τP τ₂) :
    (∀ l, τ₁ (D.C.coord l) = τ₂ (D.C.coord l)) ∧ TiltUniformlyNear Vp τ₁ τ₂ := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨hm₁, ht₁, hη₁⟩ := h₁
  obtain ⟨hm₂, -, hη₂⟩ := h₂
  have heq : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x → τ₁ s = τ₂ s := by
    intro x s hs
    exact IsFractionRing.injective O (FractionRing O) ((hη₁ x s hs).symm.trans (hη₂ x s hs))
  have ht : ∀ l, τ₁ (D.C.coord l) = τ₂ (D.C.coord l) := fun l => heq (xb l) _ (hxb l).symm
  have hp : ∀ (τ : D.S →+* O) s, s ∈ Ideal.span {(p : D.S)} → τ s = 0 := by
    intro τ s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hs
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have hxal : boundaryMonomialAt D.C τ₁ = boundaryMonomialAt D.C τ₂ := by
    unfold boundaryMonomialAt; exact Finset.prod_congr rfl fun i _ => by rw [ht i]
  refine ⟨ht, boundaryMonomialAt D.C τ₁, ht₁.2, fun s => ?_⟩
  obtain ⟨x, y, hxy⟩ := (D.modπb 1).1 s
  obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective (D.ιb x)
  have hmem : s - s₀ - (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial D.C) ^ 1 * y ∈ Ideal.span {(p : D.S)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hs₀, hxy, sub_self]
  have e : ∀ τ : D.S →+* O, τ s = τ s₀ + boundaryMonomialAt D.C τ * τ y := by
    intro τ
    have h0 := hp τ _ hmem
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial at h0
    rw [map_sub, map_sub, map_mul, pow_one, map_prod] at h0
    simp only [map_pow] at h0
    unfold boundaryMonomialAt
    linear_combination h0
  have h0 : τ₁ s₀ = τ₂ s₀ := heq x s₀ hs₀
  have hd : τ₂ s - τ₁ s = boundaryMonomialAt D.C τ₁ * (τ₂ y - τ₁ y) := by rw [e τ₁, e τ₂, h0, hxal]; ring
  rw [hd, map_mul]
  exact mul_le_of_le_one_right zero_le (Vp.le_one _)

theorem tiltDist_eq_zero_of_coord_eq {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {τ₁ τ₂ : S →+* O}
    (h : ∀ l, τ₁ (C.coord l) = τ₂ (C.coord l)) : tiltDist Vp C τ₁ τ₂ = 0 := by
  unfold tiltDist
  refine le_antisymm (Finset.sup_le fun i _ => ?_) zero_le
  rw [h i, sub_self, map_zero, zero_div]
end

theorem partnersInClosedBall (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : PartnersInClosedBall p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy P Q τ hP hQ
  have hAC : MonicPolynomialsHaveRoots Vp := hstd.2.2.2.2.2.2.1
  obtain ⟨D, hD, jP, τ₁, hChartLiftP, hT₁, hC₁⟩ := hP
  obtain ⟨D', hD', jQ', τQ', hLQ', hTQ', hCQ'⟩ := hQ
  obtain ⟨jQ, hLQ⟩ := ((toTiltPairWithCoherence yy).cohere D hD D' hD' Q τ ⟨jQ', τQ', hLQ', hTQ', hCQ'⟩).2 ⟨τ₁, hT₁⟩
  obtain ⟨jQ2, τ₂, hLQ2, hT₂, hC₂⟩ :=
    yy.tiltData.T.indep D' hD' D hD Q τ ⟨jQ', τQ', hLQ', hTQ', hCQ'⟩ ⟨jQ, hLQ⟩ ⟨τ₁, hT₁⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hch, -⟩ := yy.tiltData.clauses
  obtain ⟨-, -, -, -, -, xb, hxx⟩ := hch D hD
  obtain ⟨ht, hNB⟩ := coord_eq_and_tiltUniformlyNear_of_isChartForm D xb hxx hT₁ hT₂
  have hLP' := hChartLiftP
  have hLQ2' := hLQ2
  obtain ⟨-, ⟨τ₀, hlP⟩, hdP, -, -⟩ := hLP'
  obtain ⟨-, ⟨τ₀', hlQ⟩, hdQ, -, -⟩ := hLQ2'
  have hCD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceDistanceOfUniformNear (V := Vp) D.n D.S hAC D.C jP jQ2 τ₀ τ₀' τ₁ τ₂ hlP hlQ hdP hdQ hC₁ hC₂
  have hdB := tiltDist_eq_zero_of_coord_eq (Vp := Vp) D.C ht
  obtain ⟨hsc, hlt⟩ := hCD.1.2 ⟨hNB, by rw [hdB]; exact zero_lt_one⟩
  have hmax := hCD.2 hsc hlt
  rw [hdB, max_eq_right zero_le] at hmax
  have hle : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.C jP jQ2 ≤ Vp.v (boundaryMonomialAt D.C τ₁) := hmax ▸ le_max_left _ _
  refine ⟨_, ⟨D, hD, jP, hChartLiftP, rfl⟩, D, hD, jP, jQ2, hChartLiftP, hLQ2, hsc, ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNorm_monomial_eq_of_isLift Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hdP hlP,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.valuation_prod_pow_eq_boundaryMonomialAt Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hlP hdP hC₁]
  exact_mod_cast hle

end LiftedIdealNormBounds
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
