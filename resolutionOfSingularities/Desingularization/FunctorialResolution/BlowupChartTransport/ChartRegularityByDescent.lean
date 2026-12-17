import Desingularization.FunctorialResolution.BlowupChartTransport.PointsOverCharts
import Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.LaurentTorus
import Desingularization.FunctorialResolution.BlowupChartFiniteness.FiniteGeneration
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.FunctorialResolution.SmoothPairIndependence.GoodPoints
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ChartImage
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartTransport

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

set_option maxHeartbeats 8000000 in
theorem chart_regularity_of_descent (hX : NormalizedChartIsoFractions.{u}) (hF : NormalizedChartRegularity.{u}) (hDe : PsiIdealDescends.{u}) : RegularChartAtParameter.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hfin hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet mc cc hcc hccnz c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hρemb g hg hgnz t₀ ht₀
  have hgu : IsUnit ((awayToFraction (K := K) (c * c') hnz) ↑g) :=
    SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgnz
  obtain ⟨φ, hφ⟩ := hX k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet mc cc hcc hccnz c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hρemb g hg hgnz
  have hF' := hF k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet mc cc hcc hccnz c c' hc hc' hc𝔠 hc'𝔠 ρ hρemb g hg
  obtain ⟨G, hGVB, hGspan⟩ := hDe k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet mc cc hcc hccnz c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hρemb g hg hgnz
  have : Algebra.FiniteType k A := hfin
  obtain ⟨Θ, hΘ⟩ := chart_is_laurent_extension k A K 𝔠 IS Q S.reesAlgebra_fg s e (fun D hD => (hDim.1 D hD).1) c c' hc hc' ρ hρemb g
  dsimp only at hF' hGspan
  have hΘaN : ∀ y, Θ (awayNormalized (ρ := ρ) hc hc' (weightedFittingIdeal k Q hc hc' s e) g y) =
      AddMonoidAlgebra.single 0 y :=
    fun y => hΘ y _ (coe_awayNormalized hc hc' _ g y)
  have hcomp : Θ.toRingHom.comp (awayNormalized (ρ := ρ) hc hc' (weightedFittingIdeal k Q hc hc' s e) g) =
      algebraMap _ (AddMonoidAlgebra _ (Fin 2 →₀ ℤ)) := by
    refine RingHom.ext fun y => ?_
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hΘaN]
    rfl
  
  obtain ⟨N, hN⟩ := NormalizedChartIdeals.exists_chartParameter_pow_mem_weightedFittingIdeal k hfin hred 𝔠 IS Q hRees s e hDim hc hc'
  have hdvdW : ∀ w ∈ weightedFittingIdeal k Q hc hc' s e,
      algebraMap (Q.Chart hc hc') ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) (ρ g) ∣
        algebraMap (Q.Chart hc hc') ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) w := by
    intro w hw
    have hb : algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) w * IsLocalization.Away.invSelf (ρ g) ∈
        blowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
      Algebra.subset_adjoin ⟨w, hw, rfl⟩
    refine ⟨⟨_, (isIntegral_algebraMap (R := blowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))
      (A := Localization.Away (ρ g)) (x := ⟨_, hb⟩))⟩, ?_⟩
    apply Subtype.ext
    show algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) w =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) *
        (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) w * IsLocalization.Away.invSelf (ρ g))
    have h1 : algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) * IsLocalization.Away.invSelf (ρ g) = 1 :=
      IsLocalization.Away.mul_invSelf (ρ g)
    calc algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) w
        = algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) w *
            (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) * IsLocalization.Away.invSelf (ρ g)) := by
          rw [h1, mul_one]
      _ = _ := by ring
  obtain ⟨r₀, v, hr₀, hpar⟩ := exists_chartParameter_eq hRees hc hc' hc𝔠 hc'𝔠 hnz hρemb
  have ht : (t₀ : Localization.Away g) = algebraMap _ (Localization.Away g) r₀ := by
    apply chartToFraction_injective hnz g hgu
    rw [chartToFraction_algebraMap]
    exact ht₀.trans hr₀.symm
  have haN : awayNormalized (ρ := ρ) hc hc' (weightedFittingIdeal k Q hc hc' s e) g t₀ =
      algebraMap (Q.Chart hc hc') ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) (ρ r₀) := by
    apply Subtype.ext
    rw [coe_awayNormalized, ht]
    exact IsLocalization.map_eq _ _
  have hTdvd : awayNormalized (ρ := ρ) hc hc' (weightedFittingIdeal k Q hc hc' s e) g t₀ ∣
      algebraMap (Q.Chart hc hc') ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))
        (Q.chartParameter hc hc') := by
    rw [haN, hpar]
    exact ⟨_, map_mul _ _ _⟩
  have : IsNoetherianRing ↥(normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g) := by
    have : IsNoetherianRing ↥(normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) :=
      ValuativeIdealBounds.isNoetherianRing_of_fg k hfin _
        (BlowupChartFiniteness.chart_algebra_adjoin_image_fg hfin hred cc hcc hnz _ _)
    exact isNoetherianRing_of_ringEquiv _ φ.symm
  letI : Algebra k (Q.Chart hc hc') := JetSetup.chartAlgebra hc hc'
  letI : Algebra k ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  have hI : Ideal.span (jetIdealSet S Ach J d
        ((algebraMap (Q.Chart hc hc') ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
          (algebraMap (↥Q.bigradedAlgebra) (Q.Chart hc hc')))
        ((algebraMap (Q.Chart hc hc') ↥(normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)))
          (Q.chartParameter hc hc'))) =
      Ideal.map (awayNormalized (ρ := ρ) hc hc' (weightedFittingIdeal k Q hc hc' s e) g)
        (Ideal.span {y : ↥(normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g) |
          awayToFractions 𝔠 IS c c' hnz g hgu (y : Localization.Away g) ∈
            valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)}) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro f hf
      refine (Ideal.span_le.2 ?_) (hGspan f hf)
      rintro r ⟨h, hh, hr⟩
      have hy : awayToFractions 𝔠 IS c c' hnz g hgu ((φ.symm h : _) : Localization.Away g) = (h : K) := by
        have := hφ (φ.symm h)
        rw [RingEquiv.apply_symm_apply] at this
        exact this.symm
      rw [embedding_relation_eq hRees hc hc' hc𝔠 hc'𝔠 hnz hρemb _ g hgu (φ.symm h) r (by rw [hy]; exact hr)]
      refine Ideal.mem_map_of_mem _ (Ideal.subset_span ?_)
      show awayToFractions 𝔠 IS c c' hnz g hgu ((φ.symm h : _) : Localization.Away g) ∈
        valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)
      rw [hy]
      exact hGVB h hh
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      apply Ideal.subset_span
      obtain ⟨hfm, hbound⟩ := hy
      intro κ _ _ hκ η hη0 hη1 P hP i₀ y' hy'
      have hP' : ∀ x, P.eval x = η.toRingHom (algebraMap (Q.Chart hc hc') _ (algebraMap _ (Q.Chart hc hc') x)) :=
        fun x => hP x
      have hρg : η.toRingHom (algebraMap (Q.Chart hc hc') _ (ρ g)) ≠ 0 := by
        intro h0
        obtain ⟨z, hz⟩ := hdvdW _ hN
        have hpow : η (algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc')) ^ N = 0 := by
          rw [← map_pow, ← map_pow, hz, map_mul η]
          exact mul_eq_zero_of_left h0 _
        have hT0 : η (algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc')) = 0 := by
          first
          | exact pow_eq_zero_iff_of_pos.mp hpow
          | exact pow_eq_zero hpow
          | exact eq_zero_of_pow_eq_zero hpow
        rw [hT0] at hη0
        simp [hahnNorm] at hη0
      have hgood : S.IsGoodPoint P (η (algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc'))) := by
        refine ⟨fun c0 => ?_, fun n n' m0 hm => ?_, ?_, hη0, hη1⟩
        · rw [hP', ← η.commutes c0]
          show η _ = η (algebraMap (Q.Chart hc hc') _ (algebraMap A (Q.Chart hc hc') (algebraMap k A c0)))
          congr 1
        · rw [hP', hP', chart_shift_eq_parameter_mul hc hc' hm, map_mul (algebraMap (Q.Chart hc hc') _)]
          exact map_mul η _ _
        · exact S.isUnit_jetLift_f.map (P.eval.comp (algebraMap A _))
      have hlies := exists_point_over hRees hc hc' hc𝔠 hc'𝔠 hnz hρemb (weightedFittingIdeal k Q hc hc' s e) g hgu φ hφ
        η.toRingHom P hP' hρg
      have key := hbound κ hκ P _ _ hgood hlies i₀ y' hy'
      have hsymm : φ.symm ⟨_, hfm⟩ = y := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext (hφ y).symm
      rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom, hsymm] at key
      exact key
  have h1 := nregOver_map_ringEquiv
    (S' := AddMonoidAlgebra ↥(normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g) (Fin 2 →₀ ℤ)) Θ hF'.1
  have hmap : Ideal.map Θ (Ideal.map (awayNormalized (ρ := ρ) hc hc' (weightedFittingIdeal k Q hc hc' s e) g)
        (Ideal.span {y : ↥(normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g) | awayToFractions 𝔠 IS c c' hnz g hgu (y : Localization.Away g) ∈
          valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)})) =
      Ideal.map (algebraMap _ (AddMonoidAlgebra _ (Fin 2 →₀ ℤ)))
        (Ideal.span {y : ↥(normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g) | awayToFractions 𝔠 IS c c' hnz g hgu (y : Localization.Away g) ∈
          valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)}) := by
    rw [← hcomp, ← Ideal.map_map]
    rfl
  rw [hI, hmap] at h1
  have h3 := nregOver_of_dvd h1 (map_dvd Θ hTdvd)
  rw [hΘaN] at h3
  exact LaurentDescent.normalized_regularity_descends_from_laurent _ 2 _ _ h3

end

end Desingularization.FunctorialResolution.BlowupChartTransport
