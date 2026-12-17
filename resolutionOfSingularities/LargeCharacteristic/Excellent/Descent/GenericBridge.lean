import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.GenericParts
import LargeCharacteristic.Excellent.Generic
import LargeCharacteristic.PBasisRegular

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

namespace Descent

open IsLocalRing

theorem genericBridge_regularLocal_isIntegrallyClosed {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [IsRegularLocalRing O] [CharP O p] : IsIntegrallyClosed O := by
  classical
  have hOdom : IsDomain O := IsRegularLocalRing.isDomain O
  set Oh := AdicCompletion (maximalIdeal O) O
  have : IsNoetherianRing Oh := completion_isNoetherianRing O p
  obtain ⟨n, t, hn, ht⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal O
  obtain ⟨ψ, hψ, -⟩ := excGeneric_completion_ident (p := p) t ht hn
  obtain ⟨χ, -⟩ := excGeneric_exists_equiv hψ
  let φ : Oh ≃+* MvPowerSeries (Fin n) (ResidueField O) := χ
  have : IsIntegrallyClosed (MvPowerSeries (Fin n) (ResidueField O)) :=
    mvPowerSeries_isIntegrallyClosed _
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField O)) := NoZeroDivisors.to_isDomain _
  have hOhic : IsIntegrallyClosed Oh := IsIntegrallyClosed.of_equiv φ.symm
  have hOhdom : IsDomain Oh := Function.Injective.isDomain φ.toRingHom φ.injective
  let θ : O →+* Oh := algebraMap O Oh
  have hθinj : Function.Injective θ := by
    intro u v huv
    change algebraMap O Oh u = algebraMap O Oh v at huv
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at huv
    exact AdicCompletion.of_injective (maximalIdeal O) O huv
  have hle : nonZeroDivisors O ≤ (nonZeroDivisors Oh).comap θ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective θ hθinj
  let Θ : FractionRing O →+* FractionRing Oh := IsLocalization.map (FractionRing Oh) θ hle
  have hΘ : ∀ u : O, Θ (algebraMap O (FractionRing O) u) = algebraMap Oh (FractionRing Oh) (θ u) :=
    fun u => IsLocalization.map_eq hle u
  rw [isIntegrallyClosed_iff (FractionRing O)]
  intro z hz
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective O z
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨P, hPm, hP⟩ := hz
  have hint : IsIntegral Oh (Θ (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) s)) := by
    refine ⟨P.map θ, hPm.map θ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap Oh (FractionRing Oh)).comp θ = Θ.comp (algebraMap O (FractionRing O)) := by
      ext u
      exact (hΘ u).symm
    rw [h1, ← Polynomial.hom_eval₂, hP, map_zero]
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing Oh)).mp hOhic hint
  have hmem : θ a ∈ (Ideal.span {s}).map θ := by
    rw [Ideal.map_span, Set.image_singleton]
    refine Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩
    apply IsFractionRing.injective Oh (FractionRing Oh)
    have hθs : algebraMap Oh (FractionRing Oh) (θ s) ≠ 0 := by
      rw [map_ne_zero_iff _ (IsFractionRing.injective Oh (FractionRing Oh))]
      exact (map_ne_zero_iff _ hθinj).mpr hs0
    rw [map_mul, hy, map_div₀, hΘ, hΘ, div_mul_cancel₀ _ hθs]
  have hmem' : a ∈ Ideal.span {s} := by
    have := flatLocal_comap_map_eq (A := O) (B := Oh) (Ideal.span {s})
    rw [← this]
    exact hmem
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hmem'
  refine ⟨c, ?_⟩
  have hs' : algebraMap O (FractionRing O) s ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))]
    exact hs0
  rw [map_mul, mul_div_cancel_right₀ _ hs']

theorem genericBridge_isRegularLocalRing_of_ringEquiv {O O' : Type*} [CommRing O] [CommRing O']
    [IsRegularLocalRing O] (e : O ≃+* O') : IsRegularLocalRing O' := by
  haveI : Nontrivial O' := e.injective.nontrivial
  haveI : IsLocalRing O' := IsLocalRing.of_surjective' (e : O →+* O') e.surjective
  haveI : IsNoetherianRing O' := isNoetherianRing_of_ringEquiv O e
  rw [isRegularLocalRing_iff]
  have h1 : (maximalIdeal O).map (e : O →+* O') = maximalIdeal O' :=
    excGeneric_map_maximalIdeal_ringEquiv e
  have h2 : (maximalIdeal O').map (e.symm : O' →+* O) = maximalIdeal O :=
    excGeneric_map_maximalIdeal_ringEquiv e.symm
  have hfg : (maximalIdeal O).FG := (maximalIdeal O).fg_of_isNoetherianRing
  have hfg' : (maximalIdeal O').FG := (maximalIdeal O').fg_of_isNoetherianRing
  have h3 : (maximalIdeal O').spanFinrank = (maximalIdeal O).spanFinrank := by
    apply le_antisymm
    · rw [← h1]
      exact Ideal.spanFinrank_map_le_of_fg _ hfg
    · rw [← h2]
      exact Ideal.spanFinrank_map_le_of_fg _ hfg'
  rw [h3, ← ringKrullDim_eq_of_ringEquiv e]
  exact IsRegularLocalRing.spanFinrank_maximalIdeal

theorem genericBridge_isRegularRing_of_isLocalization_away {C A : Type*} [CommRing C] [IsNoetherianRing C]
    [CommRing A] [Algebra C A] (c : C) [IsLocalization.Away c A]
    (hreg : ∀ (P : Ideal C) [P.IsPrime], c ∉ P → IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularRing A := by
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing (Submonoid.powers c) A inferInstance
  refine ⟨fun P' hP' => ?_⟩
  haveI := hP'
  let P : Ideal C := P'.comap (algebraMap C A)
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  have hcP : c ∉ P := by
    intro hc
    have hu : IsUnit (algebraMap C A c) := IsLocalization.Away.algebraMap_isUnit c
    exact (Ideal.IsPrime.ne_top ‹P'.IsPrime›) (Ideal.eq_top_of_isUnit_mem _ hc hu)
  haveI := hreg P hcP
  have : IsLocalization.AtPrime (Localization.AtPrime P') P :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers c) _ P'
  exact genericBridge_isRegularLocalRing_of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Localization.AtPrime P')).toRingEquiv

theorem genericBridge_exists_basicOpen_regular {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    [Algebra.FiniteType B C] (hB : IsExcellentRing B) (z : Ideal C) [z.IsPrime]
    (hz : IsRegularLocalRing (Localization.AtPrime z)) :
    ∃ c : C, c ∉ z ∧ ∀ (P : Ideal C) [P.IsPrime], c ∉ P → IsRegularLocalRing (Localization.AtPrime P) := by
  have hU := hB.2.2.1 C
  obtain ⟨V, ⟨c, rfl⟩, hzV, hVU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (⟨z, inferInstance⟩ : PrimeSpectrum C) ∈
      {w : PrimeSpectrum C | IsRegularLocalRing (Localization.AtPrime w.asIdeal)} from hz) hU
  refine ⟨c, hzV, fun P _ hcP => ?_⟩
  exact hVU (show (⟨P, inferInstance⟩ : PrimeSpectrum C) ∈ PrimeSpectrum.basicOpen c from hcP)

theorem genericBridge_isRegularLocalRing_atPrime_bot {D : Type*} [CommRing D] [IsDomain D] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal D)) := by
  have h : (⊥ : Ideal D).primeCompl = nonZeroDivisors D := by
    ext x
    simp [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]
  haveI : IsLocalization (nonZeroDivisors D) (Localization.AtPrime (⊥ : Ideal D)) := h ▸ inferInstance
  exact genericBridge_isRegularLocalRing_of_ringEquiv
    (IsLocalization.algEquiv (nonZeroDivisors D) (FractionRing D)
      (Localization.AtPrime (⊥ : Ideal D))).toRingEquiv

theorem genericBridge_exists_generators {C : Type u} [CommRing C] [IsNoetherianRing C] (z : Ideal C) [z.IsPrime]
    (hz : IsRegularLocalRing (Localization.AtPrime z)) :
    ∃ (h : ℕ) (t : Fin h → C) (ε : C), ε ∉ z ∧ (∀ i, t i ∈ z) ∧
      (∀ g ∈ z, ε * g ∈ Ideal.span (Set.range t)) ∧ z.height = h := by
  classical
  obtain ⟨n, th, hn, hspan⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal (Localization.AtPrime z)
  choose tσ htσ using fun i => IsLocalization.surj z.primeCompl (th i)
  let t : Fin n → C := fun i => (tσ i).1
  have ht_alg : ∀ i, algebraMap C (Localization.AtPrime z) (t i) =
      th i * algebraMap C _ (tσ i).2 := fun i => (htσ i).symm
  have hmax : maximalIdeal (Localization.AtPrime z) =
      (Ideal.span (Set.range t)).map (algebraMap C (Localization.AtPrime z)) := by
    rw [Ideal.map_span, ← Set.range_comp, ← hspan]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hu : IsUnit (algebraMap C (Localization.AtPrime z) (tσ i).2) :=
        IsLocalization.map_units _ (tσ i).2
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have : th i = algebraMap C _ (t i) * v := by
        rw [ht_alg, mul_assoc, hv, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [Function.comp_apply]
      rw [ht_alg]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have htz : ∀ i, t i ∈ z := by
    intro i
    have h1 : algebraMap C (Localization.AtPrime z) (t i) ∈ maximalIdeal (Localization.AtPrime z) := by
      rw [hmax]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    rwa [← Localization.AtPrime.under_maximalIdeal (I := z), Ideal.mem_under]
  have heach : ∀ g ∈ z, ∃ m : C, m ∉ z ∧ m * g ∈ Ideal.span (Set.range t) := by
    intro g hg
    have h1 : algebraMap C (Localization.AtPrime z) g ∈
        (Ideal.span (Set.range t)).map (algebraMap C (Localization.AtPrime z)) := by
      rw [← hmax, ← Localization.AtPrime.under_maximalIdeal (I := z)] at *
      exact hg
    obtain ⟨m, hm, hmg⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff z.primeCompl _ _ _).mp h1
    exact ⟨m, hm, hmg⟩
  obtain ⟨s, hs⟩ := (inferInstance : IsNoetherianRing C).noetherian z
  choose! m hm1 hm2 using fun g (hg : g ∈ (s : Set C)) =>
    heach g (hs ▸ Ideal.subset_span hg)
  let ε : C := ∏ g ∈ s, m g
  have hε : ε ∉ z := by
    intro h
    obtain ⟨g, hg, hgz⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hm1 g hg hgz
  have hεs : ∀ g ∈ s, ε * g ∈ Ideal.span (Set.range t) := by
    intro g hg
    show (∏ g ∈ s, m g) * g ∈ _
    rw [← Finset.prod_erase_mul s m hg, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hm2 g hg)
  refine ⟨n, t, ε, hε, htz, fun g hg => ?_, ?_⟩
  · rw [← hs] at hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hεs x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  · have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height z (Localization.AtPrime z)
    rw [hn] at h1
    exact_mod_cast h1.symm

theorem genericBridge_spread_regular {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B]
    [IsNoetherianRing B] [CharP B p] (hB : IsExcellentRing B) (q : Ideal B) [q.IsPrime]
    (Q₀ : Ideal B) [Q₀.IsPrime] (hQ₀ : Q₀ ≤ q)
    (hreg : haveI : (q.map (Ideal.Quotient.mk Q₀)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ₀)
      IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk Q₀)))) :
    ∃ γ : B, γ ∉ q ∧ ∀ s : B, γ ∣ s → s ∉ q → ∀ P : Ideal (Localization.Away s),
      P = Q₀.map (algebraMap B (Localization.Away s)) →
      IsIntegrallyClosed (Localization.Away s ⧸ P) ∧ IsRegularRing (Localization.Away s ⧸ P) ∧
      ∃ (h : ℕ) (t : Fin h → Localization.Away s ⧸ P),
        (q.map (algebraMap B (Localization.Away s))).map (Ideal.Quotient.mk P) =
          Ideal.span (Set.range t) ∧
        ((q.map (algebraMap B (Localization.Away s))).map (Ideal.Quotient.mk P)).height = h ∧
        IsRegularRing ((Localization.Away s ⧸ P) ⧸ Ideal.span (Set.range t)) := by
  classical
  have hp : p.Prime := Fact.out
  haveI hqb : (q.map (Ideal.Quotient.mk Q₀)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ₀)
  obtain ⟨c, hcq, hcreg⟩ := genericBridge_exists_basicOpen_regular (B := B) (C := B ⧸ Q₀) hB _ hreg
  obtain ⟨γ₁, rfl⟩ := Ideal.Quotient.mk_surjective c
  haveI : IsDomain (B ⧸ q) := Ideal.Quotient.isDomain q
  obtain ⟨d, hd0, hdreg⟩ := genericBridge_exists_basicOpen_regular (B := B) (C := B ⧸ q) hB ⊥
    genericBridge_isRegularLocalRing_atPrime_bot
  obtain ⟨δ, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨h, t, εb, hεq, htq, hεgen, hheight⟩ := genericBridge_exists_generators _ hreg
  obtain ⟨ε, rfl⟩ := Ideal.Quotient.mk_surjective εb
  have hγ₁ : γ₁ ∉ q := fun h' => hcq ((Ideal.mem_quotient_iff_mem hQ₀).mpr h')
  have hδ : δ ∉ q := fun h' => hd0 (by
    show Ideal.Quotient.mk q δ ∈ (⊥ : Ideal (B ⧸ q))
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact h')
  have hε : ε ∉ q := fun h' => hεq ((Ideal.mem_quotient_iff_mem hQ₀).mpr h')
  refine ⟨γ₁ * δ * ε, fun h' => ?_, fun s hs hsq P hP => ?_⟩
  · rcases (‹q.IsPrime›).mem_or_mem h' with h'' | h''
    · rcases (‹q.IsPrime›).mem_or_mem h'' with h''' | h'''
      · exact hγ₁ h'''
      · exact hδ h'''
    · exact hε h''
  · subst hP
    have hdisj : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) (Q₀ : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact hsq (hQ₀ ((‹Q₀.IsPrime›).mem_of_pow_mem n hn))
    haveI hPp : (Q₀.map (algebraMap B (Localization.Away s))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away s) Q₀ ‹_› hdisj
    haveI hAw : IsLocalization.Away (Ideal.Quotient.mk Q₀ s)
        (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) := by
      have h1 : IsLocalization (Algebra.algebraMapSubmonoid (B ⧸ Q₀) (Submonoid.powers s))
          (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) := inferInstance
      rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at h1
    have hdvd : Ideal.Quotient.mk Q₀ γ₁ ∣ Ideal.Quotient.mk Q₀ s := map_dvd _ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hs))
    have hregA : IsRegularRing (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) :=
      genericBridge_isRegularRing_of_isLocalization_away (Ideal.Quotient.mk Q₀ s) fun P' _ hsP =>
        hcreg P' fun hc => hsP (Ideal.mem_of_dvd _ hdvd hc)
    have hcharA : ∀ (P' : Ideal (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))))
        [P'.IsPrime], CharP (Localization.AtPrime P') p := by
      intro P' _
      haveI : IsDomain (Localization.AtPrime P') := IsRegularLocalRing.isDomain _
      have h0 := congrArg (algebraMap B (Localization.AtPrime P')) (CharP.cast_eq_zero B p)
      rw [map_natCast, map_zero] at h0
      exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
    have hicA : IsIntegrallyClosed (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) := by
      apply IsIntegrallyClosed.of_localization_maximal
      intro P' _ _
      haveI := hcharA P'
      exact genericBridge_regularLocal_isIntegrallyClosed (p := p)
    refine ⟨hicA, hregA, ?_⟩
    have hcomm : (Ideal.Quotient.mk (Q₀.map (algebraMap B (Localization.Away s)))).comp
        (algebraMap B (Localization.Away s)) =
        (algebraMap (B ⧸ Q₀) (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s)))).comp
          (Ideal.Quotient.mk Q₀) := by
      ext b
      rfl
    have hqA : (q.map (algebraMap B (Localization.Away s))).map
        (Ideal.Quotient.mk (Q₀.map (algebraMap B (Localization.Away s)))) =
        (q.map (Ideal.Quotient.mk Q₀)).map
          (algebraMap (B ⧸ Q₀) (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s)))) := by
      rw [Ideal.map_map, Ideal.map_map, hcomm]
    have hsunit : IsUnit (algebraMap (B ⧸ Q₀)
        (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) (Ideal.Quotient.mk Q₀ s)) :=
      IsLocalization.Away.algebraMap_isUnit _
    have hunitε : IsUnit (algebraMap (B ⧸ Q₀)
        (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) (Ideal.Quotient.mk Q₀ ε)) :=
      isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (dvd_trans (dvd_mul_left _ _) hs))) hsunit
    have hspanEq : (q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀)
        (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s)))) =
        Ideal.span (Set.range fun i => algebraMap (B ⧸ Q₀)
          (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) (t i)) := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro g hg
        rw [Ideal.mem_comap]
        have h1 := hεgen g hg
        have h2 := Ideal.mem_map_of_mem (algebraMap (B ⧸ Q₀)
          (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s)))) h1
        rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
        obtain ⟨v, hv⟩ := hunitε.exists_left_inv
        have h3 := Ideal.mul_mem_left _ v h2
        rwa [← mul_assoc, hv, one_mul] at h3
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_map_of_mem _ (htq i)
    have hdisj2 : Disjoint ((Submonoid.powers (Ideal.Quotient.mk Q₀ s)) : Set (B ⧸ Q₀))
        (q.map (Ideal.Quotient.mk Q₀) : Set (B ⧸ Q₀)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact hsq ((Ideal.mem_quotient_iff_mem hQ₀).mp ((‹(q.map (Ideal.Quotient.mk Q₀)).IsPrime›).mem_of_pow_mem n hn))
    refine ⟨h, fun i => algebraMap (B ⧸ Q₀)
      (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) (t i), hqA.trans hspanEq, ?_, ?_⟩
    · rw [hqA, IsLocalization.height_map_of_disjoint (Submonoid.powers (Ideal.Quotient.mk Q₀ s)) _ hdisj2,
        hheight]
    · rw [← hspanEq]
      haveI h1 : IsLocalization.Away (Ideal.Quotient.mk (q.map (Ideal.Quotient.mk Q₀)) (Ideal.Quotient.mk Q₀ s))
          ((Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) ⧸
            (q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀)
              (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))))) := by
        have h0 : IsLocalization (Algebra.algebraMapSubmonoid ((B ⧸ Q₀) ⧸ q.map (Ideal.Quotient.mk Q₀))
            (Submonoid.powers (Ideal.Quotient.mk Q₀ s)))
            ((Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) ⧸
              (q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀)
                (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))))) := inferInstance
        rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at h0
      let eD := DoubleQuot.quotQuotEquivQuotOfLE hQ₀
      letI : Algebra (B ⧸ q) ((Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) ⧸
          (q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀)
            (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))))) :=
        ((algebraMap _ _).comp eD.symm.toRingHom).toAlgebra
      have h2 := IsLocalization.isLocalization_of_base_ringEquiv
        (Submonoid.powers (Ideal.Quotient.mk (q.map (Ideal.Quotient.mk Q₀)) (Ideal.Quotient.mk Q₀ s)))
        ((Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) ⧸
          (q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀)
            (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))))) eD
      rw [Submonoid.map_powers] at h2
      have heDs : eD (Ideal.Quotient.mk (q.map (Ideal.Quotient.mk Q₀)) (Ideal.Quotient.mk Q₀ s)) =
          Ideal.Quotient.mk q s :=
        DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk s hQ₀
      rw [heDs] at h2
      haveI : IsLocalization.Away (Ideal.Quotient.mk q s)
          ((Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) ⧸
            (q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀)
              (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))))) := h2
      have hdvd2 : Ideal.Quotient.mk q δ ∣ Ideal.Quotient.mk q s :=
        map_dvd _ (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hs))
      exact genericBridge_isRegularRing_of_isLocalization_away (Ideal.Quotient.mk q s) fun P' _ hsP =>
        hdreg P' fun hc => hsP (Ideal.mem_of_dvd _ hdvd2 hc)

end Descent

end Excellent

end LargeCharacteristic

end
