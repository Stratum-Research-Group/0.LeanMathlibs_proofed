import LargeCharacteristic.Excellent.Descent.GenericBridge

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

namespace Descent

open IsLocalRing

theorem genericBridge_spread_regular_of_mem {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B]
    [IsNoetherianRing B] (hB : IsExcellentRing B) (q : Ideal B) [q.IsPrime]
    (Q₀ : Ideal B) [Q₀.IsPrime] (hQ₀ : Q₀ ≤ q) (hpQ : ((p : ℕ) : B) ∈ Q₀)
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
      have h1 : algebraMap B (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))) ((p : ℕ) : B) = 0 := by
        rw [IsScalarTower.algebraMap_apply B (Localization.Away s)
          (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s))), Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hpQ
      have h0 : ((p : ℕ) : Localization.AtPrime P') = 0 := by
        rw [← map_natCast (algebraMap B (Localization.AtPrime P')),
          IsScalarTower.algebraMap_apply B (Localization.Away s ⧸ Q₀.map (algebraMap B (Localization.Away s)))
            (Localization.AtPrime P'), h1, map_zero]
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
