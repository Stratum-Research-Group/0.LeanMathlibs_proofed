import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PolynomialLocalizationEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas (PolynomialLocalization)

universe u

namespace RegularParameterDescent

theorem mem_span_singleton_iff_mem_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} (a y : R) :
    y ∈ Ideal.span {a} ↔ (y : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {(a : K)} := by
  rw [Ideal.mem_span_singleton']
  show _ ↔ (y : K) ∈ Submodule.span R {(a : K)}
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Subalgebra.smul_def]; rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext (by rw [← hc, Subalgebra.smul_def]; rfl)⟩

theorem mem_radical_span_singleton_iff_mem_radicalIn {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} (a y : R) :
    y ∈ (Ideal.span {a}).radical ↔ (y : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {(a : K)} := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨y.2, n, by simpa only [SubmonoidClass.coe_pow] using (mem_span_singleton_iff_mem_spanIn a (y ^ n)).1 hn⟩
  · rintro ⟨-, n, hn⟩
    exact ⟨n, (mem_span_singleton_iff_mem_spanIn a (y ^ n)).2 (by simpa only [SubmonoidClass.coe_pow] using hn)⟩

theorem spanIn_eq_of_span_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} (a b : R)
    (h : Ideal.span {a} = Ideal.span {b}) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(a : K)} = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(b : K)} := by
  have hab : ∀ a b : R, Ideal.span {a} = Ideal.span {b} →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(a : K)} ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(b : K)} := by
    intro a b h w hw
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hw
    have : a ∈ Ideal.span {b} := h ▸ Ideal.mem_span_singleton_self a
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 this
    refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.2 ⟨c * d, ?_⟩
    rw [hc, ← hd]
    simp only [MulMemClass.coe_mul]
    ring
  exact Set.Subset.antisymm (hab a b h) (hab b a h.symm)

end RegularParameterDescent

theorem sncDescendsFromProductChartOfPolynomialLocalization : SncDescendsFromProductChartOfPolynomialLocalization.{u} := by
  intro _ k _ _ Kb K _ _ _ _ N ι β hind hgen A h R' g hA hh h0 hR' hgA hs
  classical
  have hAB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  have hc : R'.comap ι ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A := WeightedProductChart.comap_mem_spec_of_mem_spec_productChart ι β hind A hh h0 hR'
  have hlocR' : IsLocalRing R' := hAB.loc_iff.1 (hAB.spec_iff.1 hR').1
  have hch := (WeightedProductChart.isAffineChart_productChart_and_spec_eq ι β hind hgen A hA h hh h0).1
  obtain ⟨hreg', m, z, S, hspan, hdim, hradz⟩ :=
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions.strictNormalCrossingsRegular k K _ R' ⟨_, hch, hR'⟩).1 hs
  have hpt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint (R'.comap ι) := ⟨A, hA, hc⟩
  have hlocR : IsLocalRing (R'.comap ι) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing (R'.comap ι) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  obtain ⟨Pq, hP, φ, hPc, hφ⟩ := RegularParameterDescent.exists_polynomialLocalization_ringEquiv ι β hind hgen hA hh h0 hR'
  obtain ⟨f, hfdef⟩ : ∃ f : R'.comap ι →+* R',
      f = (φ : PolynomialLocalization (R'.comap ι) N Pq →+* R').comp
        (algebraMap (R'.comap ι) (PolynomialLocalization (R'.comap ι) N Pq)) := ⟨_, rfl⟩
  have hf : ∀ r : R'.comap ι, ((f r : R') : K) = ι r := fun r => by rw [hfdef]; exact hφ r
  obtain ⟨hpr, hcm⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.polynomialLocalizationPreservesPrimes (R'.comap ι) N Pq hPc
  have hregR : IsRegularLocalRing (R'.comap ι) :=
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.polynomialLocalizationIsRegularIff (R'.comap ι) N Pq hPc).2 (IsRegularLocalRing.of_ringEquiv φ.symm)
  let e' := S.equivFin
  let x : Fin S.card → R' := fun l => z (e'.symm l)
  have hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x :=
    RegularParameterDescent.isPartOfRegularSystemOfParameters_comp_of_injective z (RegularParameterDescent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal z hspan hdim) (fun l => (e'.symm l : Fin m))
      (Subtype.val_injective.comp e'.symm.injective)
  have hprodx : (∏ l, x l) = ∏ i ∈ S, z i := by
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv e'.symm _ _ (fun _ => rfl)
  have hAle : A ≤ R'.comap ι := (hAB.spec_iff.1 hc).2.1
  let gR : R'.comap ι := ⟨g, hAle hgA⟩
  have hrad : (Ideal.span {f gR}).radical = (Ideal.span {∏ l, x l}).radical := by
    ext y
    rw [RegularParameterDescent.mem_radical_span_singleton_iff_mem_radicalIn, RegularParameterDescent.mem_radical_span_singleton_iff_mem_radicalIn, hf gR, hprodx]
    have h1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R' {ι g} =
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {ι g}) := by
      unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductPullbackNormAndSncPrincipal.globalSpanIn_globalSpanIn_of_le le_rfl]
    rw [h1]
    exact Iff.of_eq (congrArg (fun T => (y : K) ∈ T) hradz)
  obtain ⟨t, α, ht, hα, hsp⟩ := RegularParameterDescent.exists_span_eq_prod_pow_of_map_radical_eq f
    (RegularParameterDescent.comap_maximalIdeal_eq_of_comap_maximalIdeal_eq _ φ f hfdef (RegularParameterDescent.comap_maximalIdeal_polynomialLocalization (R'.comap ι) N Pq hPc))
    (RegularParameterDescent.isPrime_map_of_isPrime_map _ φ f hfdef hpr) (RegularParameterDescent.comap_map_eq_of_comap_map_eq _ φ f hfdef hcm)
    (RegularParameterDescent.isPrincipal_of_map_isPrincipal_of_forall _ φ f hfdef (fun I hI => (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.polynomialLocalizationIsPrincipalIff (R'.comap ι) N Pq hPc I).2 hI))
    gR x hx hrad
  exact (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) (R'.comap ι) S.card t α ht hα
    (RegularParameterDescent.spanIn_eq_of_span_eq gR _ hsp)).1

theorem sncDescendsFromProductChart (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductPullbackNormAndSncPrincipal.SncDescendsFromProductChart k :=
  sncDescendsFromProductChartOfPolynomialLocalization sncDescendsFromPolynomialLocalization k

end AscendingCharts.BlowupProjection.ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
