import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.FormallyEtaleCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingChartCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.LocalChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.QuotientDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.RegularSystems
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ResidueTranscendenceBases
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.QuotientFiniteType
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.CoordinateMapAndZeroingVariables
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingCharts
open IsLocalRing MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.mem_coords_castAdd {S : Type*} [CommRing S] {m d : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (m + d) S) (hC : ∀ j, C.α (Fin.natAdd m j) = 0) :
    ∀ l ∈ C.xs, ∃ j, l = Fin.castAdd d j := by
  intro l hl
  have h1 := C.α_pos l hl
  induction l using Fin.addCases with
  | left j => exact ⟨j, rfl⟩
  | right j => rw [hC j] at h1; exact absurd h1 (by norm_num)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.germ_ring_charts (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingCharts.{u} p := by
  intro A _ _ _ q _ Rl _ _ _ _ m x f ι Bq σ hxq hspan hdim hf hfq hp hσ hcol hcl hBZ hZB
  classical
  set M : Submonoid ℤ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p).primeCompl with hMdef
  haveI : IsLocalization M (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl.{u} p _
  obtain ⟨hy, hli, hpr, hnd, u0, α, hασ, hfα⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.germ_local_chart q x f Bq σ hxq hspan hdim hf hcol hcl hBZ hZB
  obtain ⟨n0, hn0⟩ := hZB ⟨q, inferInstance⟩ le_rfl hfq
  have hα : ∃ i, α i ≠ 0 := ⟨σ ⟨n0, hn0⟩, hασ _⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
  have hpq : ((p : ℕ) : A) ∈ q := hc ▸ q.mul_mem_left c hfq
  obtain ⟨⟨a0, s0⟩, hs0⟩ := IsLocalization.mk'_surjective q.primeCompl (algebraMap A Rl c * u0)
  dsimp only at hs0
  have heq : algebraMap A Rl (s0 * ((p : ℕ) : A)) = algebraMap A Rl (a0 * ∏ i, x i ^ α i) := by
    have e1 : algebraMap A Rl ((p : ℕ) : A) =
        IsLocalization.mk' Rl a0 s0 * algebraMap A Rl (∏ i, x i ^ α i) := by
      rw [← hc, map_mul, hfα, hs0, map_prod]; simp only [map_pow]; ring
    rw [map_mul, e1, show ∀ a b c : Rl, a * (b * c) = (b * a) * c from fun a b c => by ring,
      IsLocalization.mk'_spec, map_mul]
  obtain ⟨c1, hc1⟩ := (IsLocalization.eq_iff_exists q.primeCompl Rl).1 heq
  have hs : (c1 : A) * s0 ∉ q := q.primeCompl.mul_mem c1.2 s0.2
  have hps : ((c1 : A) * s0) * ((p : ℕ) : A) = (∏ i, x i ^ α i) * ((c1 : A) * a0) := by
    calc ((c1 : A) * s0) * ((p : ℕ) : A) = (c1 : A) * (s0 * (p : A)) := by ring
      _ = (c1 : A) * (a0 * ∏ i, x i ^ α i) := hc1
      _ = _ := by ring
  obtain ⟨d, b, t, ht, hws⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.exists_transcendence_basis_residue (Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Rl := Rl) M q p hpq
  have hmax : q.map (algebraMap A Rl) = Ideal.span (Set.range fun i => algebraMap A Rl (x i)) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal q Rl).trans hspan.symm
  have hpu : ¬ IsUnit ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
    intro hu
    have := hu.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A)
    rw [map_natCast] at this
    exact ‹q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ hpq this)
  have hΛ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_int_sub_mem M p hpu
  obtain ⟨h, hh, B, _, _, hB, S, _, τ, hfe, hfp, gg, σS, hσs, hker, hσx⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.exists_local_chart_presentation (Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p q x α hα hxq hmax hdim hΛ _ _ hs hps b t ht hws
  obtain ⟨C, hCt, hCα1, hCα2, hCFF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.exists_chart_of_formallyEtale M p τ hfe hfp α gg
  have hFF : Ideal.span {C.equation p} = RingHom.ker σS := by rw [hker, hCFF]
  let e : (S ⧸ Ideal.span {C.equation p}) ≃+* B :=
    (Ideal.quotEquivOfEq hFF).trans (RingHom.quotientKerEquivOfSurjective hσs)
  have he : ∀ s : S, e (Ideal.Quotient.mk _ s) = σS s := fun s => rfl
  let ψ : A →+* S ⧸ Ideal.span {C.equation p} := e.symm.toRingHom.comp (algebraMap A B)
  have heψ : ∀ a, e (ψ a) = algebraMap A B a := fun a => e.apply_symm_apply _
  have hψx : ∀ i, ψ (x i) = Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord (Fin.castAdd d i)) := by
    intro i; apply e.injective; rw [heψ, he, hCt, hσx]
  have hψp : ψ ((p : ℕ) : A) = Ideal.Quotient.mk (Ideal.span {C.equation p}) ((p : ℕ) : S) := by
    rw [map_natCast, map_natCast]
  have hdisj : Disjoint (Submonoid.powers h : Set A) q := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hh (‹q.IsPrime›.mem_of_pow_mem k hk)
  haveI hqB : (q.map (algebraMap A B)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) B q ‹_› hdisj
  set P : Ideal (S ⧸ Ideal.span {C.equation p}) := (q.map (algebraMap A B)).comap e.toRingHom with hPdef
  haveI hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hPc : P.comap ψ = q := by
    rw [hPdef, Ideal.comap_comap]
    have : e.toRingHom.comp ψ = algebraMap A B := RingHom.ext heψ
    rw [this]; exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) B ‹q.IsPrime› hdisj
  letI : Algebra A (S ⧸ Ideal.span {C.equation p}) := ψ.toAlgebra
  have hloc : IsLocalization.Away h (S ⧸ Ideal.span {C.equation p}) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers h) (AlgEquiv.ofRingEquiv (f := e.symm) (fun a => rfl))
  have hLA := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := Submonoid.powers h)
    (T := Localization.AtPrime P) P
  have hPc' : P.comap (algebraMap A (S ⧸ Ideal.span {C.equation p})) = q := hPc
  have key : ∀ (I : Ideal A) [I.IsPrime], I = q → IsLocalization.AtPrime (Localization.AtPrime P) I →
      IsLocalization.AtPrime (Localization.AtPrime P) q := by
    intro I _ hI hI'; subst hI; exact hI'
  haveI := key _ hPc' hLA
  let E : Localization.AtPrime P ≃ₐ[A] Rl := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime P) Rl
  have hE : ∀ a, E (algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P) (ψ a)) = algebraMap A Rl a :=
    fun a => E.commutes a
  let L : ι → Finset (Fin (m + d)) := fun n =>
    if hn : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n then {Fin.castAdd d (σ ⟨n, hn⟩)} else ∅
  have hgft : (τ.comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (MvPolynomial (Fin (m + d)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).FiniteType :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_finitePresentation hfp)
      (RingHom.finiteType_algebraMap.2 inferInstance)
  refine ⟨m + d, S, inferInstance, C, ψ, h, L, P, hPp, hh, hloc, hPc, ⟨_, hgft⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hft := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.intCast_quotient_finiteType M _ hgft p
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isDomain_localization_quotient_p p C hft _ ?_ ?_
    · rw [Ideal.mem_comap, ← hψp]
      have : ((p : ℕ) : A) ∈ P.comap ψ := hPc.symm ▸ hpq
      exact this
    · intro i hi
      obtain ⟨j, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.mem_coords_castAdd C hCα2 i hi
      rw [Ideal.mem_comap, ← hψx]
      have : x j ∈ P.comap ψ := hPc.symm ▸ hxq j
      exact this
  · exact Function.Injective.isDomain E.toRingEquiv.toRingHom E.injective
  · rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    have hprod : Ideal.Quotient.mk (Ideal.span {C.equation p}) (∏ i, C.coord i ^ C.α i) = ψ (∏ i, x i ^ α i) := by
      rw [map_prod, map_prod, Fin.prod_univ_add]
      simp only [map_pow, hCα1, hCα2, pow_zero, map_one, Finset.prod_const_one, mul_one, hψx]
    rw [hprod]
    have hu : algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P) (ψ f) =
        E.symm (u0 : Rl) * algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P) (ψ (∏ i, x i ^ α i)) := by
      apply E.injective
      rw [map_mul, E.apply_symm_apply, hE, hE, hfα, map_prod]
      simp only [map_pow]
    rw [hu, Ideal.span_singleton_mul_left_unit (u0.isUnit.map E.symm)]
  · intro n
    by_cases hn : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n
    · have hL : L n = {Fin.castAdd d (σ ⟨n, hn⟩)} := dif_pos hn
      refine ⟨?_, fun P' hP' => ?_⟩
      · rw [hL, Finset.singleton_subset_iff]
        by_contra hx
        exact hασ ⟨n, hn⟩ (by rw [← hCα1]; exact C.α_zero _ hx)
      · have hle : (PrimeSpectrum.comap ψ P').asIdeal ≤ q := by
          rw [← hPc]; exact Ideal.comap_mono hP'
        rw [hcol ⟨n, hn⟩ _ hle, hL]
        simp only [Finset.mem_singleton, exists_eq_left, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hψx]
    · have hL : L n = ∅ := dif_neg hn
      refine ⟨by rw [hL]; exact Finset.empty_subset _, fun P' hP' => ?_⟩
      have hle : (PrimeSpectrum.comap ψ P').asIdeal ≤ q := by
        rw [← hPc]; exact Ideal.comap_mono hP'
      rw [hL]
      simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
      exact fun hB => hn (hcl n _ hle hB)
  · intro l hl
    obtain ⟨j, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.mem_coords_castAdd C hCα2 l hl
    rw [← hψx]
    have : Prime (E (algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P) (ψ (x j)))) := by
      rw [hE]; exact hpr j
    exact (MulEquiv.prime_iff (E : Localization.AtPrime P ≃* Rl)).1 this
  · intro l hl l' hl' hne hd
    obtain ⟨j, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.mem_coords_castAdd C hCα2 l hl
    obtain ⟨j', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.mem_coords_castAdd C hCα2 l' hl'
    have hjj : j ≠ j' := fun h => hne (h ▸ rfl)
    rw [← hψx, ← hψx] at hd
    have := map_dvd E hd
    rw [hE, hE] at this
    exact hnd j j' hjj this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingCharts
