import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdjoinedLocalizationEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedChartOfCompletedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentGradedChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedZariskiChartOverMixedLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradedLiftMixedLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison MvPolynomial
universe u

variable {p : ℕ} [Fact p.Prime]

theorem gradedZariskiChartOverMixedLaurentExtension (Λ : Type u) [CommRing Λ] : GradedZariskiChartOverMixedLaurentExtension (p := p) Λ := by
  intro K K' _ _ _ _ _ _ j F F' zc h l e₁ e₂ z hzc hhA hhl h0 hz hzw hp hgr hsub hpi
  classical
  obtain ⟨hInv, 𝒢, hxw, hσgr⟩ := hzc
  obtain ⟨hs, hsl, hhs⟩ := hσgr.1 l ⟨h, hhA⟩ hhl
  choose w hw using hzw
  obtain ⟨C₀, ht, hzz, hxs, hα, hα0, hg⟩ :=
    existsChartOnCompletedPolynomial p zc.n (e₁ + e₂) zc.S (CompletedPolynomialRing zc.C (e₁ + e₂)) zc.C (toCompletion zc.C _) (isCompletedPolynomialRing_completedPolynomialRing zc.C _) inferInstance
  obtain ⟨C', hτ, hxs', hα', hg'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.exists_strictLogChart_completedLocalization p C₀ (invertedElement zc.C e₁ e₂ hs)
  have hL := CompletedChartLocalization.isCompletedLocalization_completedLocalization C₀ (invertedElement zc.C e₁ e₂ hs)
  have htC' : ∀ l, C'.coord l = CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (C₀.coord l) := fun l => by
    show C'.τ (MvPolynomial.X l) = _
    rw [hτ]; rfl
  have h0x : C₀.monomial = toCompletion zc.C (e₁ + e₂) (MvPolynomial.C zc.C.monomial) := by
    rw [StrictLogChart.monomial, Fin.prod_univ_add]
    simp only [ht, hα, hα0, pow_zero, Finset.prod_const_one, mul_one, StrictLogChart.monomial, map_prod, map_pow]
  have h'x0 : C'.monomial = CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) C₀.monomial := by
    simp only [StrictLogChart.monomial, htC', hα', map_prod, map_pow]
  have h'x : C'.monomial = CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C (e₁ + e₂) (MvPolynomial.C zc.C.monomial)) := by
    rw [h'x0, h0x]
  have h'F : C'.definingEquation p = CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C (e₁ + e₂) (MvPolynomial.C (zc.C.definingEquation p))) := by
    rw [StrictLogChart.definingEquation, StrictLogChart.definingEquation, h'x, hg', hg]
    simp only [RingHom.map_sub, map_mul, map_natCast]
  have ht' : ∀ i, C'.coord (Fin.castAdd _ i) =
      CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C _ (MvPolynomial.C (zc.C.coord i))) := fun i => by rw [htC', ht]
  have hz' : ∀ k, C'.coord (Fin.natAdd zc.n k) = CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C _ (X k)) := fun k => by
    rw [htC', hzz]
  have hπ : zc.fch.ι (∏ i, zc.xA i ^ zc.C.α i) = Ideal.Quotient.mk _ zc.C.monomial := by
    simp only [map_prod, map_pow, zc.hx, StrictLogChart.monomial, StrictLogChart.coord]
  obtain ⟨fch1, hc1, hX1⟩ := exists_chartOfAffine_localizationAway_mvPolynomial zc.C (∏ i, zc.xA i ^ zc.C.α i) zc.fch hπ hs ⟨h, hhA⟩ hhs.symm e₁ e₂
    (toCompletion zc.C _) (isCompletedPolynomialRing_completedPolynomialRing zc.C _) C₀ h0x (CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs)) hL C' h'x h'F
  have hEC : ∀ a : zc.A, adjoinedLocalizationEquiv zc.A h hhA h0 e₁ e₂ z hz (algebraMap _ _ (MvPolynomial.C a)) = toAwayMixedLaurent zc.A h z a := fun a =>
    Subtype.ext (adjoinedLocalizationEquiv_C zc.A h hhA h0 e₁ e₂ z hz a)
  have hEX : ∀ k, adjoinedLocalizationEquiv zc.A h hhA h0 e₁ e₂ z hz (algebraMap _ _ (X k)) = ⟨z k, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal.var_mem_laurentChart _ z k⟩ :=
    fun k => Subtype.ext (adjoinedLocalizationEquiv_X zc.A h hhA h0 e₁ e₂ z hz k)
  have hI : (Ideal.span {algebraMap _ _ (MvPolynomial.C (∏ i, zc.xA i ^ zc.C.α i) :
      MvPolynomial (Fin (e₁ + e₂)) zc.A)}).map (adjoinedLocalizationEquiv zc.A h hhA h0 e₁ e₂ z hz).toRingHom =
      Ideal.span {∏ l, coordinatesWithAdjoined zc.A h z zc.xA l ^ C'.α l} := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    have hpw : ∀ i, toAwayMixedLaurent zc.A h z (zc.xA i) ^ zc.C.α i = adjoinedLocalizationEquiv zc.A h hhA h0 e₁ e₂ z hz
        (algebraMap _ _ (MvPolynomial.C (zc.xA i ^ zc.C.α i) : MvPolynomial (Fin (e₁ + e₂)) zc.A)) := fun i => by
      rw [map_pow, map_pow, map_pow, hEC]
    rw [Fin.prod_univ_add]
    simp only [coordinatesWithAdjoined_castAdd, coordinatesWithAdjoined_natAdd, hα', hα, hα0, pow_zero, Finset.prod_const_one, mul_one]
    rw [Finset.prod_congr rfl (fun i _ => hpw i), ← map_prod, ← map_prod, ← map_prod]
    rfl
  obtain ⟨fch', hfch'⟩ := exists_chartOfAffine_of_ringEquiv fch1 (adjoinedLocalizationEquiv zc.A h hhA h0 e₁ e₂ z hz) _ hI
  have hup : ∀ (a : zc.A) (s : zc.S), zc.fch.ι a = Ideal.Quotient.mk _ s →
      fch'.ι (toAwayMixedLaurent zc.A h z a) = Ideal.Quotient.mk _
        (CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C _ (MvPolynomial.C s))) := by
    intro a s has
    rw [← hEC]; exact (hfch' _).trans (hc1 a s has)
  have hxA : ∀ l, fch'.ι (coordinatesWithAdjoined zc.A h z zc.xA l) = Ideal.Quotient.mk _ (C'.coord l) := by
    intro l
    refine Fin.addCases (fun i => ?_) (fun k => ?_) l
    · rw [coordinatesWithAdjoined_castAdd, hup _ _ (zc.hx i), ht']
    · rw [coordinatesWithAdjoined_natAdd, ← hEX]; exact (hfch' _).trans ((hX1 k).trans (by rw [hz']))
  obtain ⟨𝒢', hwt, hin𝒢, hinZ, hfrac⟩ := exists_gradedChart_extend_completedLocalization zc.C 𝒢 e₁ e₂ w hs hsl (toCompletion zc.C _) (isCompletedPolynomialRing_completedPolynomialRing zc.C _)
    C₀ h0x (CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs)) hL C' ht' hz' h'x h'F
  let zc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) F'.X :=
    { n := zc.n + (e₁ + e₂), S := CompletedChartLocalization.CompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs), C := C', A := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension zc.A h z,
      chart := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.isNormalAffineChart_of_spec_subset F'.var
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.fg_awayMixedLaurentExtension zc.A zc.chart.1 h z) hsub,
      sub := hsub, xA := coordinatesWithAdjoined zc.A h z zc.xA, fch := fch', hx := hxA,
      pi := fun R hR => by
        rw [hpi R hR, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.pullToExtension_eq_spanIn F.var zc.sub zc.pi
          (fun a ha => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal.algebraMap_mem_laurentChart _ z (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.le_adjoinInverse zc.A h ha)) hR]
        congr 2
        rw [Fin.prod_univ_add]
        simp only [coordinatesWithAdjoined_castAdd, coordinatesWithAdjoined_natAdd, hα', hα, hα0, pow_zero, Finset.prod_const_one, mul_one]
        have hpw : ∀ i, toAwayMixedLaurent zc.A h z (zc.xA i) ^ zc.C.α i = adjoinedLocalizationEquiv zc.A h hhA h0 e₁ e₂ z hz
            (algebraMap _ _ (MvPolynomial.C (zc.xA i ^ zc.C.α i) : MvPolynomial (Fin (e₁ + e₂)) zc.A)) := fun i => by
          rw [map_pow, map_pow, map_pow, hEC]
        rw [Finset.prod_congr rfl (fun i _ => hpw i), ← map_prod, ← map_prod, ← map_prod, hEC]
        rfl }
  refine ⟨zc', rfl, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces.isHomogeneous_awayMixedLaurentExtension id hgr hInv hhl z (fun i => ⟨w i, hw i⟩), 𝒢',
    finSumFinEquiv.symm, (CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs)).comp ((toCompletion zc.C _).comp MvPolynomial.C),
    fun i hi => ?_, ?_, fun k => ?_, fun l => ?_, fun l l' hl => ?_, fun a x s₀ hx has => ?_, fun l => ?_,
    fun l l' hl => ?_, fun i => ?_⟩
  · change i ∈ C'.xs at hi
    rw [hxs', hxs] at hi
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_map.mp hi
    change ((coordinatesWithAdjoined zc.A h z zc.xA (Fin.castAdd _ i0) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension zc.A h z) : K') ∈ F'.G.pc (𝒢'.wt _)
    rw [coordinatesWithAdjoined_castAdd, hwt, Fin.castAddEmb_apply, Fin.append_left]
    exact hgr _ _ (hxw i0 hi0)
  · obtain ⟨V, hV⟩ := hL.unit.exists_right_inv
    exact isGradedChartMap_awayMixedLaurentExtension F.G F'.G hgr hInv hhA h0 hhl z hz w hw zc.C zc.fch.ι 𝒢 hσgr hs hhs.symm C'
      ((CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs)).comp (toCompletion zc.C _)) h'x h'F V hV 𝒢' (hfrac V hV) fch1.ι hc1 hX1
      fch'.ι hfch'
  · change z k ∈ F'.G.pc (𝒢'.wt (finSumFinEquiv (Sum.inr k)))
    rw [hwt, finSumFinEquiv_apply_right, Fin.append_right]; exact hw k
  · refine Fin.addCases (fun i => ?_) (fun k => ?_) l
    · change ((coordinatesWithAdjoined zc.A h z zc.xA (Fin.castAdd _ i) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension zc.A h z) : K') = _
      rw [coordinatesWithAdjoined_castAdd, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]; rfl
    · change ((coordinatesWithAdjoined zc.A h z zc.xA (Fin.natAdd _ k) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension zc.A h z) : K') = _
      rw [coordinatesWithAdjoined_natAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  · have hl' : l = Fin.castAdd _ l' := by
      rw [← finSumFinEquiv_apply_left, ← hl, Equiv.apply_symm_apply]
    subst hl'
    change _ = C'.coord _
    rw [ht']; rfl
  · have hx' : x = toAwayMixedLaurent zc.A h z a := Subtype.ext hx
    subst hx'
    exact hup a s₀ has
  · change l ∈ C'.xs ↔ _
    rw [hxs', hxs]
    constructor
    · intro hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hl
      exact ⟨l', by rw [Fin.castAddEmb_apply, finSumFinEquiv_symm_apply_castAdd], hl'⟩
    · rintro ⟨l', hl, hl'⟩
      have : l = Fin.castAdd _ l' := by rw [← finSumFinEquiv_apply_left, ← hl, Equiv.apply_symm_apply]
      exact Finset.mem_map.mpr ⟨l', hl', by rw [this]; rfl⟩
  · have hl' : l = Fin.castAdd _ l' := by
      rw [← finSumFinEquiv_apply_left, ← hl, Equiv.apply_symm_apply]
    subst hl'
    change C'.α _ = _
    rw [hα', hα]
  · change IsUnit (C'.coord (finSumFinEquiv (Sum.inr (Fin.castAdd e₂ i))))
    rw [finSumFinEquiv_apply_right, hz']
    have hu : IsUnit (CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (invertedElement zc.C e₁ e₂ hs)) := hL.unit
    have hu' : IsUnit (CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C _ (MvPolynomial.C hs)) *
        ∏ k : Fin e₁, CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C _ (MvPolynomial.X (Fin.castAdd e₂ k)))) := by
      simpa only [invertedElement, map_mul, map_prod] using hu
    exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem
      (fun k : Fin e₁ => CompletedChartLocalization.toCompletedLocalization C₀ (invertedElement zc.C e₁ e₂ hs) (toCompletion zc.C _ (MvPolynomial.X (Fin.castAdd e₂ k))))
      (Finset.mem_univ i)) (isUnit_of_mul_isUnit_right hu')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
