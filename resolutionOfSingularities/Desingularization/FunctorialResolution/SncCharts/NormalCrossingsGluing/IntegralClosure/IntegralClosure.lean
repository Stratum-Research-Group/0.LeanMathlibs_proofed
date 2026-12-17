import Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.LocalizationMaps
import Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.IntegralClosure
import Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.Localization
import Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.PrimeCharts
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.NormalizedBlowupOverlaps.ChartsAgree
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.LaurentDescent.NormalizedBlowups
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IntegralClosure
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

universe u

section

def _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime {C : Type u} [CommRing C] (τ : C) (Q : Ideal C) [Q.IsPrime] : Prop :=
  _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q) (Ideal.span {algebraMap C (Localization.AtPrime Q) τ}) Fin.elim0

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSimpleNormalCrossing_of_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (e : R ≃+* R')
    (x : R) (x' : R') (hx : e x = x') (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {x}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (Ideal.span {x'}) Fin.elim0 := by
  subst hx
  exact _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isSimpleNormalCrossing_span_of_ringEquiv e x h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_congr_element {C : Type u} [CommRing C] {τ τ' : C} (Q : Ideal C) [Q.IsPrime] (h : τ = τ') (hs : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime τ Q) :
    _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime τ' Q := by
  subst h
  exact hs

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_congr_prime {C : Type u} [CommRing C] (τ : C) {P P' : Ideal C} [P.IsPrime] [P'.IsPrime] (h : P = P')
    (hs : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime τ P) : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime τ P' := by
  subst h
  exact hs

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_comap_iff {C D : Type u} [CommRing C] [CommRing D] [Algebra C D] (M : Submonoid C) [IsLocalization M D]
    (q : Ideal D) [q.IsPrime] (τ : C) :
    _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime τ (q.comap (algebraMap C D)) ↔ _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap C D τ) q := by
  haveI : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap C D)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime q) q
  let e := IsLocalization.algEquiv (q.comap (algebraMap C D)).primeCompl
    (Localization.AtPrime (q.comap (algebraMap C D))) (Localization.AtPrime q)
  have he : e (algebraMap C _ τ) = algebraMap D (Localization.AtPrime q) (algebraMap C D τ) := by
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply C D (Localization.AtPrime q)]
  constructor
  · intro h
    exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSimpleNormalCrossing_of_ringEquiv e.toRingEquiv _ _ he h
  · intro h
    exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSimpleNormalCrossing_of_ringEquiv e.symm.toRingEquiv _ _ (by
      show e.symm _ = _
      rw [← he, AlgEquiv.symm_apply_apply]) h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_ringEquiv {C D : Type u} [CommRing C] [CommRing D] (e : C ≃+* D) (q : Ideal D) [q.IsPrime] (τ : C)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime τ (q.comap e)) : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (e τ) q :=
  _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSimpleNormalCrossing_of_ringEquiv (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap e)) (Localization.AtPrime q) e
      (e.map_primeCompl_comap_eq q)) _ _ (IsLocalization.ringEquivOfRingEquiv_eq _ _) h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_of_away_equiv {R₀ C C' : Type u} [CommRing R₀] [CommRing C] [CommRing C'] [Algebra R₀ C] [Algebra R₀ C']
    (x : C) (x' : C') (Φ : Localization.Away x ≃ₐ[R₀] Localization.Away x') (Q : PrimeSpectrum C)
    (hx : x ∉ Q.asIdeal) (t : R₀) :
    ∃ Q' : PrimeSpectrum C', (∀ r : R₀, algebraMap R₀ C r ∈ Q.asIdeal → algebraMap R₀ C' r ∈ Q'.asIdeal) ∧
      (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap R₀ C' t) Q'.asIdeal → _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap R₀ C t) Q.asIdeal) := by
  have hd : Disjoint ((Submonoid.powers x : Submonoid C) : Set C) (Q.asIdeal : Set C) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime x).2 hx
  have hp : (Q.asIdeal.map (algebraMap C (Localization.Away x))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) _ Q.asIdeal Q.isPrime hd
  have hc : (Q.asIdeal.map (algebraMap C (Localization.Away x))).comap (algebraMap C (Localization.Away x)) =
      Q.asIdeal := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) _ Q.isPrime hd
  let e : Localization.Away x' ≃+* Localization.Away x := Φ.symm.toRingEquiv
  let q : Ideal (Localization.Away x') := (Q.asIdeal.map (algebraMap C (Localization.Away x))).comap e
  haveI : q.IsPrime := Ideal.comap_isPrime e _
  have hcomm : ∀ r : R₀, e (algebraMap C' (Localization.Away x') (algebraMap R₀ C' r)) =
      algebraMap C (Localization.Away x) (algebraMap R₀ C r) := by
    intro r
    rw [← IsScalarTower.algebraMap_apply]
    have h1 : e (algebraMap R₀ (Localization.Away x') r) = algebraMap R₀ (Localization.Away x) r :=
      Φ.symm.commutes r
    rw [h1, IsScalarTower.algebraMap_apply R₀ C (Localization.Away x)]
  refine ⟨⟨q.comap (algebraMap C' (Localization.Away x')), inferInstance⟩, ?_, ?_⟩
  · intro r hr
    show e (algebraMap C' (Localization.Away x') (algebraMap R₀ C' r)) ∈
      Q.asIdeal.map (algebraMap C (Localization.Away x))
    rw [hcomm r]
    exact Ideal.mem_map_of_mem _ hr
  · intro h
    have h1 : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap C' (Localization.Away x') (algebraMap R₀ C' t)) q :=
      (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_comap_iff (Submonoid.powers x') q _).1 h
    have h2 := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_ringEquiv e _ _ h1
    have h3 := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_congr_element _ (hcomm t) h2
    exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_congr_prime _ hc ((_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_comap_iff (Submonoid.powers x) _ _).2 h3)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_overlap {R₀ : Type u} [CommRing R₀] (I : Ideal R₀) {a b : R₀} (ha : a ∈ I) (hb : b ∈ I)
    (Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I a))
    (hx : (⟨_, _root_.Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem I a hb⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I a) ∉ Q.asIdeal) (t : R₀) :
    ∃ Q' : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I b),
      (∀ r : R₀, algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I a) r ∈ Q.asIdeal → algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I b) r ∈ Q'.asIdeal) ∧
      (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I b) t) Q'.asIdeal → _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I a) t) Q.asIdeal) := by
  obtain ⟨Φ⟩ := _root_.Desingularization.FunctorialResolution.ProofSteps.normalized_charts_agree_on_overlaps R₀ I a b ha hb ⟨_, _root_.Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem I a hb⟩
    ⟨_, _root_.Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem I b ha⟩ rfl rfl
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_of_away_equiv (C := _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I a) (C' := _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I b) _ _ Φ Q hx t

section

variable {R₀ R₀' : Type u} [CommRing R₀] [CommRing R₀'] [Algebra R₀ R₀'] (s : R₀) [IsLocalization.Away s R₀']
  (I : Ideal R₀) (f : R₀)

include s in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_baseChange (t : R₀)
    (hreg : ∀ Q₀ : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f), algebraMap R₀ _ t ∈ Q₀.asIdeal →
      _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f) t) Q₀.asIdeal)
    (Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)))
    (hQ : algebraMap R₀' _ (algebraMap R₀ R₀' t) ∈ Q.asIdeal) :
    _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap R₀' (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f))
      (algebraMap R₀ R₀' t)) Q.asIdeal := by
  obtain ⟨α, hloc, ht⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.exists_normalizedBlowupChart_localization_map (R₀' := R₀') s I f
  letI := α.toAlgebra
  haveI := hloc
  have h1 := hreg ⟨Q.asIdeal.comap α, inferInstance⟩ (by show α _ ∈ Q.asIdeal; rw [ht]; exact hQ)
  have h2 := (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_comap_iff (Submonoid.powers (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f) s)) Q.asIdeal _).1 h1
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_congr_element _ (ht t) h2

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.hasNormalCrossingsOnNormalizedBlowup_localizationAway {A₁ : Type u} [CommRing A₁] (t₁ : A₁) (JS : Ideal A₁) (u₁ : A₁)
    (hreg : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JS t₁) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (JS.map (algebraMap A₁ (Localization.Away u₁))) (algebraMap A₁ (Localization.Away u₁) t₁) := by
  intro x hx Q hQ
  obtain ⟨⟨⟨x₀, hx₀⟩, ⟨m, hm⟩⟩, h⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u₁) (Localization.Away u₁)).1 hx
  simp only at h
  have hx₁ : algebraMap A₁ (Localization.Away u₁) x₀ ∈ JS.map (algebraMap A₁ (Localization.Away u₁)) :=
    Ideal.mem_map_of_mem _ hx₀
  have hun : IsUnit (⟨_, _root_.Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem _ x hx₁⟩ :
      _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (JS.map (algebraMap A₁ (Localization.Away u₁))) x) := by
    have e : (⟨_, _root_.Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem _ x hx₁⟩ :
        _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (JS.map (algebraMap A₁ (Localization.Away u₁))) x) =
        algebraMap (Localization.Away u₁) _ (algebraMap A₁ _ m) := by
      apply Subtype.ext
      show algebraMap _ (Localization.Away x) (algebraMap A₁ _ x₀) * IsLocalization.Away.invSelf x =
        algebraMap _ (Localization.Away x) (algebraMap A₁ (Localization.Away u₁) m)
      rw [← h, map_mul, mul_right_comm, IsLocalization.Away.mul_invSelf, one_mul]
    rw [e]
    exact (IsLocalization.map_units (Localization.Away u₁) (⟨m, hm⟩ : Submonoid.powers u₁)).map _
  obtain ⟨Q', hQ't, hQ'⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_overlap _ hx hx₁ Q
    (fun hmem => Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hun))
    (algebraMap A₁ (Localization.Away u₁) t₁)
  exact hQ' (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.isSncAtPrime_baseChange (R₀' := Localization.Away u₁) u₁ JS x₀ t₁ (hreg x₀ hx₀) Q' (hQ't _ hQ))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_of_mem_span {S : Type u} [CommRing S] (J : Ideal S) (t : S) (j : S) (hj : j ∈ Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J))
    (Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) j))
    (htQ : algebraMap S _ t ∈ Q.asIdeal) :
    ∃ y ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J, ∃ Q₁ : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) y),
      algebraMap S _ t ∈ Q₁.asIdeal ∧
      (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) y) t) Q₁.asIdeal →
        _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) j) t) Q.asIdeal) := by
  obtain ⟨y, hy, hyQ⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.exists_generator_not_mem _ j hj Q.asIdeal (_root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.one_not_mem_primeSpectrum Q)
  obtain ⟨Q₁, hQ₁t, hQ₁⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_overlap _ hj (Ideal.subset_span hy) Q hyQ t
  exact ⟨y, hy, Q₁, hQ₁t _ htQ, hQ₁⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_of_mem_integralClosure {S : Type u} [CommRing S] (J : Ideal S) (t : S) (y : S) (hy : y ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)
    (Q₁ : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) y)) (htQ : algebraMap S _ t ∈ Q₁.asIdeal) :
    ∃ x ∈ J, ∃ Q₂ : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) x), algebraMap S _ t ∈ Q₂.asIdeal ∧
      (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) x) t) Q₂.asIdeal →
        _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) y) t) Q₁.asIdeal) := by
  have hJI : J ≤ Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J) := fun z hz => Ideal.subset_span (_root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.mem_integralClosureIdeal_self _ z hz)
  obtain ⟨x, hx, hxQ⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.exists_mem_not_mem_of_integralClosure _ _ hJI y hy Q₁.asIdeal (_root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.one_not_mem_primeSpectrum Q₁)
  obtain ⟨Q₂, hQ₂t, hQ₂⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_overlap _ (Ideal.subset_span hy) (hJI hx) Q₁ hxQ t
  exact ⟨x, hx, Q₂, hQ₂t _ htQ, hQ₂⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_of_subalgebra_eq {S L : Type u} [CommRing S] [CommRing L] [Algebra S L] (C₁ C₂ : Subalgebra S L) (h : C₁ = C₂)
    (t : S) (Q₂ : PrimeSpectrum C₁) (htQ : algebraMap S _ t ∈ Q₂.asIdeal) :
    ∃ Q₃ : PrimeSpectrum C₂, algebraMap S _ t ∈ Q₃.asIdeal ∧
      (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S C₂ t) Q₃.asIdeal → _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S C₁ t) Q₂.asIdeal) := by
  subst h
  exact ⟨Q₂, htQ, id⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_span_integralClosure {S : Type u} [CommRing S] (J : Ideal S) (t : S) (x : S)
    (Q₂ : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) x)) (htQ : algebraMap S _ t ∈ Q₂.asIdeal) :
    ∃ Q₃ : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J x), algebraMap S _ t ∈ Q₃.asIdeal ∧
      (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J x) t) Q₃.asIdeal →
        _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IsSncAtPrime (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) x) t) Q₂.asIdeal) :=
  _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_of_subalgebra_eq _ _ (_root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.normalizedBlowupChart_integralClosure_eq J x) t Q₂ htQ

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.hasNormalCrossingsOnNormalizedBlowup_integralClosure {S : Type u} [CommRing S] (J : Ideal S) (t : S) (h : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup J t) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J)) t := by
  intro j hj Q htQ
  obtain ⟨y, hy, Q₁, h1, r1⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_of_mem_span J t j hj Q htQ
  obtain ⟨x, hx, Q₂, h2, r2⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_of_mem_integralClosure J t y hy Q₁ h1
  obtain ⟨Q₃, h3, r3⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.exists_prime_chart_span_integralClosure J t x Q₂ h2
  exact r1 (r2 (r3 (h x hx Q₃ h3)))

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_integralClosure : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsIntegralClosure.{u} := by
  intro A₁ _ t₁ JS N u₁ _ _ _ _ hreg
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.hasNormalCrossingsOnNormalizedBlowup_integralClosure _ _ (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.hasNormalCrossingsOnNormalizedBlowup_localizationAway t₁ JS u₁ hreg)

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IntegralClosure.IntegralClosure
