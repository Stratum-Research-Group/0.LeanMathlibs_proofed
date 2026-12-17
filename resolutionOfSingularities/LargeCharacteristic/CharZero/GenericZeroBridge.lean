import LargeCharacteristic.Excellent.Descent.GenericBridge
import LargeCharacteristic.CharZero.CompletionFacts

noncomputable section

universe u

namespace LargeCharacteristic.CharZero

open IsLocalRing LargeCharacteristic.Excellent.Descent

theorem genericZeroBridge_charZero_of_ringHom {K S : Type*} [Field K] [CharZero K] [CommRing S] [Nontrivial S]
    (f : K →+* S) : CharZero S :=
  ⟨fun a b h => by
    have h' : f (a : K) = f (b : K) := by rw [map_natCast, map_natCast]; exact h
    exact_mod_cast f.injective h'⟩

theorem genericZeroBridge_regularLocal_isIntegrallyClosed {k : Type*} [Field k] [CharZero k] {O : Type u}
    [CommRing O] [IsRegularLocalRing O] (j : k →+* O) : IsIntegrallyClosed O := by
  classical
  have hOdom : IsDomain O := IsRegularLocalRing.isDomain O
  set Oh := AdicCompletion (maximalIdeal O) O
  have : IsNoetherianRing Oh := CharZero.completion_isNoetherianRing O
  have hc := LocalInvariant.isLocalCompletion_adicCompletion O
  have : IsAdicComplete (maximalIdeal Oh) Oh := hc.isAdicComplete
  have : IsRegularLocalRing Oh := (CharZero.completion_isRegularLocalRing_iff O).mpr inferInstance
  have : CharZero (ResidueField Oh) :=
    genericZeroBridge_charZero_of_ringHom ((residue Oh).comp ((algebraMap O Oh).comp j))
  obtain ⟨n, -, ⟨χ⟩⟩ := CharZero.exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing Oh
  let φ : Oh ≃+* MvPowerSeries (Fin n) (ResidueField Oh) := χ.symm
  have : IsIntegrallyClosed (MvPowerSeries (Fin n) (ResidueField Oh)) :=
    mvPowerSeries_isIntegrallyClosed _
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField Oh)) := NoZeroDivisors.to_isDomain _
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
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective O x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨P, hPm, hP⟩ := hx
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

theorem genericZeroBridge_spread_regular {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [IsNoetherianRing B] [Algebra k B] (hB : IsExcellentRing B) (q : Ideal B) [q.IsPrime]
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
    have hdvd : Ideal.Quotient.mk Q₀ γ₁ ∣ Ideal.Quotient.mk Q₀ s :=
      map_dvd _ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hs))
    have hregA : IsRegularRing (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) :=
      genericBridge_isRegularRing_of_isLocalization_away (Ideal.Quotient.mk Q₀ s) fun P' _ hsP =>
        hcreg P' fun hc => hsP (Ideal.mem_of_dvd _ hdvd hc)
    have hicA : IsIntegrallyClosed (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) := by
      apply IsIntegrallyClosed.of_localization_maximal
      intro P' _ _
      exact genericZeroBridge_regularLocal_isIntegrallyClosed
        ((algebraMap (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s)))
          (Localization.AtPrime P')).comp ((Ideal.Quotient.mk (Q₀.map (algebraMap B (Localization.Away s)))).comp
            ((algebraMap B (Localization.Away s)).comp (algebraMap k B))))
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
      exact hsq ((Ideal.mem_quotient_iff_mem hQ₀).mp
        ((‹(q.map (Ideal.Quotient.mk Q₀)).IsPrime›).mem_of_pow_mem n hn))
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

end LargeCharacteristic.CharZero

end
