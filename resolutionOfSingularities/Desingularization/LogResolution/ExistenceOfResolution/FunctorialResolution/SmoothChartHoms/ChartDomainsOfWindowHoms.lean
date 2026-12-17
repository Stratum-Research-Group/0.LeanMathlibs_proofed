import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.ChartDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.SmoothnessAtPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.EtaleCancellation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.ChartDomainsOfWindowHoms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.two_le_rootExponent_of_mem_support {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (z : X.V) (hz : z ∈ (X.π.support : Set X.V)) : 2 ≤ X.r0 := by
  obtain ⟨_, m, zz, _, hdim, ⟨σ, _, _⟩, _, hcol⟩ := X.crs.2.2.2.2.2.2.2.2.2.2 z hz
  obtain ⟨n0, hn0⟩ := hcol z (specializes_refl z) hz
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact (σ ⟨n0, hn0⟩).elim0)
  have h1 : ((m : ℕ) : WithBot ℕ∞) ≤ ((X.n : ℕ) : WithBot ℕ∞) := by
    have := X.dim_le z
    rw [hdim] at this
    exact_mod_cast this
  have h2 : m ≤ X.n := by exact_mod_cast h1
  have := X.r0_ge
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.localized_chart_domain_of_window_hom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomainSmooth.{u} p := by
  intro s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ hχ₁ χ' L' γ' hχ' S'' _ _ _ Φ φq hφq hc w hz
  obtain ⟨f0, hf0⟩ := hχ'.2.2.1
  obtain ⟨f1, hf1⟩ := hχ₁.2.2.1
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have hft : ((algebraMap χ'.S S'').comp f0).FiniteType :=
    RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hf0
  have : IsNoetherianRing S'' := by
    let := ((algebraMap χ'.S S'').comp f0).toAlgebra
    have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S'' := hft
    exact Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S''
  have : IsNoetherianRing χ₁.S := by
    let := f1.toAlgebra
    have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ₁.S := hf1
    exact Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ₁.S
  have hsmS : Smooth (Spec.map (CommRingCat.ofHom φq)) := by
    have h1 : Smooth ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' S'').c ≫ f₁) := by
      have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' S'').et
      have := hf₁.1.1
      infer_instance
    rw [hc] at h1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_of_comp_etale _ _ _ _ χ₁.c χ₁.et h1
  have hsmR : φq.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hsmS
  have hfs : φq.FormallySmooth := hsmR.formallySmooth
  let F : S'' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'').equation p
  let w' : PrimeSpectrum (S'' ⧸ Ideal.span {F}) := w
  let Q : Ideal S'' := w'.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {F}))
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hmemQ : ∀ a : S'', Ideal.Quotient.mk (Ideal.span {F}) a ∈ w'.asIdeal ↔ a ∈ Q := fun a => Iff.rfl
  obtain ⟨l, hl, hlw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_coordinate_mem_of_mem_support X' χ' L' γ' hχ' S'' w hz
  have hFQ : F ∈ Q := by
    have h0 : Ideal.Quotient.mk (Ideal.span {F}) F = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [← hmemQ, h0]
    exact zero_mem _
  have hpQ : ((p : ℕ) : S'') ∈ Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.prime_mem_of_coordinate_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'') Q hFQ hl hlw
  have hprod'' : (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'').coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'').α i) ∈ Q := by
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'').coord l ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'').α l ∈ Q :=
      Ideal.pow_mem_of_mem Q hlw _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'').α_pos l hl)
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) h1
  have hprod1 : Φ.Φ (∏ i, χ₁.C.coord i ^ χ₁.C.α i) ∈ Q := by
    rw [Φ.hπ]
    exact Q.mul_mem_right _ hprod''
  rw [map_prod] at hprod1
  obtain ⟨j, -, hjQ'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).1 hprod1
  rw [map_pow] at hjQ'
  have hαj : χ₁.C.α j ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hjQ'
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 hjQ')
  have hjQ : Φ.Φ (χ₁.C.coord j) ∈ Q := hQ.mem_of_pow_mem _ hjQ'
  have hjxs : j ∈ χ₁.C.xs := by
    by_contra hn
    exact hαj (χ₁.C.α_zero j hn)
  have hj : 2 ≤ χ₁.C.α j := by
    rw [hχ₁.2.2.2.1 j]
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.two_le_rootExponent_of_mem_support X' _ hz
    have hγ := hχ₁.2.2.2.2.2.2.1 j hjxs
    rw [hf₁.2.2.1] at h2
    nlinarith
  let P1 : Ideal (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) := Q.map (Ideal.Quotient.mk _)
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')})) ≤ Q := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact hpQ
  have hP1 : P1.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmem1 : ∀ a : S'', Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')}) a ∈ P1 ↔ a ∈ Q := fun a => by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hker]
  letI : Algebra (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ).toAlgebra
  have hφq' : ∀ x, φq (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Φ.Φ x) := fun x =>
    RingHom.congr_fun hφq x
  haveI hsat : Algebra.IsSmoothAt (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) P1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_at_of_quotient χ₁.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'') Φ.Φ F φq hφq' hfs Q hFQ j hj hjQ (fun x => Ideal.quotientMap_mk (H := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.span_natCast_le_comap p Φ.Φ)) P1 hmem1
  have hΦft : Φ.Φ.FiniteType := by
    have he : Φ.Φ.comp f1 = (algebraMap χ'.S S'').comp f0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ringHom_ext_intLocalization p _ _
    exact RingHom.FiniteType.of_comp_finiteType (f := f1) (he ▸ hft)
  haveI : Algebra.FinitePresentation (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) := by
    have h1 : ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')})).comp Φ.Φ).FiniteType :=
      RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hΦft
    rw [← Ideal.quotientMap_comp_mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.span_natCast_le_comap p Φ.Φ)] at h1
    have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ).FiniteType := RingHom.FiniteType.of_comp_finiteType h1
    have h3 : Algebra.FiniteType (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) := h2
    exact Algebra.FinitePresentation.of_finiteType.1 h3
  obtain ⟨hb, hbP, hbsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) P1
  obtain ⟨h3, rfl⟩ := Ideal.Quotient.mk_surjective hb
  rw [hmem1] at hbP
  have hregE : IsRegularLocalRing (Localization.AtPrime w'.asIdeal) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_of_stalk
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' S'').et
    have : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' S'').Domain :=
      (inferInstance : IsLocallyNoetherian (Spec (CommRingCat.of (S'' ⧸ Ideal.span {F}))))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' S'').c w (X'.crs.2.2.2.2.1 _)
  have hreg1 : IsRegularLocalRing (Localization.AtPrime P1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_quotient_prime (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.intCast_finiteType_quotient_prime ⟨_, hft⟩) P1
  obtain ⟨h1, h1Q, H1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_isDomain_away_quotient ((p : ℕ) : S'') P1 inferInstance
  obtain ⟨h2, h2Q, H2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_isDomain_away_quotient F w'.asIdeal inferInstance
  rw [hmem1] at h1Q
  rw [hmemQ] at h2Q
  have hgQ : h1 * h2 * h3 ∉ Q := fun h =>
    (hQ.mem_or_mem h).elim (fun h' => (hQ.mem_or_mem h').elim h1Q h2Q) hbP
  have hd1 := H1 (h1 * h2 * h3) (Dvd.dvd.mul_right (dvd_mul_right _ _) _) (by rw [hmem1]; exact hgQ)
  have hd2 := H2 (h1 * h2 * h3) (Dvd.dvd.mul_right (dvd_mul_left _ _) _) (by rw [hmemQ]; exact hgQ)
  set G := h1 * h2 * h3 with hG
  have hFF : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away G)).equation p = algebraMap S'' (Localization.Away G) F := by
    show _ = algebraMap S'' (Localization.Away G) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S'').equation p)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ' (Localization.Away G), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ' S'', ← IsScalarTower.algebraMap_apply]
  have hA : @IsLocalization.Away _ _ G (Localization.Away G) _ (algebraMap S'' (Localization.Away G)).toAlgebra := by
    rw [toAlgebra_algebraMap]
    exact Localization.isLocalization
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient G F (algebraMap S'' (Localization.Away G)) hA _ hFF
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S'' (Localization.Away G)) (Ideal.quotientMap_comp_mk _)
  have hsmG : Smooth (Spec.map (CommRingCat.ofHom
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p ((algebraMap S'' (Localization.Away G)).comp Φ.Φ)))) := by
    have hAp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient G ((p : ℕ) : S'') (algebraMap S'' (Localization.Away G)) hA
      ((p : ℕ) : Localization.Away G) (map_natCast _ _).symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p (algebraMap S'' (Localization.Away G)))
      (Ideal.quotientMap_comp_mk _)
    have hD : ↑(PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')}) h3)) ⊆
        Algebra.smoothLocus (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) :=
      Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 hbsm
    have hDG : ↑(PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')}) G)) ⊆
        Algebra.smoothLocus (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) := by
      refine subset_trans ?_ hD
      rw [hG, map_mul]
      exact PrimeSpectrum.basicOpen_mul_le_right _ _
    have hsmL := Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 hDG
    letI : Algebra (S'' ⧸ Ideal.span {((p : ℕ) : S'')})
        (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)}) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p (algebraMap S'' (Localization.Away G))).toAlgebra
    letI : Algebra (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)})
        (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)}) :=
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p (algebraMap S'' (Localization.Away G))).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)).toAlgebra
    haveI : IsScalarTower (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')})
        (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)}) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')}) G)
        (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)}) := hAp
    let e := IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')}) G))
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')}) G))
      (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)})
    haveI : Algebra.Smooth (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)})
        (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)}) :=
      Algebra.Smooth.of_equiv (e.restrictScalars (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}))
    have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p ((algebraMap S'' (Localization.Away G)).comp Φ.Φ) =
        algebraMap (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)})
          (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)}) := by
      apply Ideal.Quotient.ringHom_ext
      ext x
      rfl
    have hR : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p ((algebraMap S'' (Localization.Away G)).comp Φ.Φ)).Smooth := by
      rw [heq, RingHom.smooth_algebraMap]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2 hR
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S'' (Localization.Away G)).toAlgebra
  have hdisj : Disjoint (↑(Submonoid.powers (Ideal.Quotient.mk (Ideal.span {F}) G)) : Set (S'' ⧸ Ideal.span {F}))
      ↑w'.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hgQ ((hmemQ _).1 (w'.isPrime.mem_of_pow_mem k hk))
  let w₂ : PrimeSpectrum (Localization.Away G ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away G)).equation p}) :=
    ⟨w'.asIdeal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S'' (Localization.Away G)),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {F}) G)) _
        w'.asIdeal inferInstance hdisj⟩
  refine ⟨G, w₂, ?_, ?_, ?_, ?_, hsmG⟩
  · apply PrimeSpectrum.ext
    change Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S'' (Localization.Away G)) (w'.asIdeal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S'' (Localization.Away G))) =
      w'.asIdeal
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {F}) G)) _
      inferInstance hdisj
  · exact IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk (Ideal.span {F}) G)
  · rw [map_natCast] at hd1
    exact hd1
  · rw [hFF]
    exact hd2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.ChartDomainsOfWindowHoms
