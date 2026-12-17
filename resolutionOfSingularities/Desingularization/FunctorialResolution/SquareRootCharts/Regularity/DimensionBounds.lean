import Mathlib
namespace Desingularization.FunctorialResolution.SquareRootCharts.Regularity.DimensionBounds
section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.height_le_height_comap_of_surjective {S S' : Type*} [CommRing S] [CommRing S'] {f : S →+* S'}
    (hf : Function.Surjective f) (Q : Ideal S') [Q.IsPrime] : Q.height ≤ (Q.comap f).height := by
  have h1 := PrimeSpectrum.height_eq_orderHeight (⟨Q, inferInstance⟩ : PrimeSpectrum S')
  have h2 := PrimeSpectrum.height_eq_orderHeight (PrimeSpectrum.comap f ⟨Q, inferInstance⟩)
  rw [PrimeSpectrum.comap_asIdeal] at h2
  rw [h1, h2]
  exact Order.height_le_height_apply_of_strictMono _ (RingHom.strictMono_comap_of_surjective hf) _

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.height_map_quotient_le_of_le {R : Type*} [CommRing R] {J I P : Ideal R} [P.IsPrime] (hJI : J ≤ I)
    (hIP : I ≤ P) :
    (P.map (Ideal.Quotient.mk I)).height ≤ (P.map (Ideal.Quotient.mk J)).height := by
  haveI : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hc : (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.factor hJI) =
      P.map (Ideal.Quotient.mk J) := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, Ideal.Quotient.factor_mk, Ideal.mem_quotient_iff_mem hIP,
      Ideal.mem_quotient_iff_mem (hJI.trans hIP)]
  rw [← hc]
  exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.height_le_height_comap_of_surjective (Ideal.Quotient.factor_surjective hJI) _

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isRegularRing_localization_submonoid {A : Type*} [CommRing A] [IsRegularRing A] (M : Submonoid A) :
    IsRegularRing (Localization M) := by
  haveI : IsNoetherianRing (Localization M) := IsLocalization.isNoetherianRing M _ inferInstance
  rw [isRegularRing_iff]
  intro Q hQ
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M Q).toRingEquiv

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.spanFinrank_maximalIdeal_le_card_add {R : Type*} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
    [P.IsPrime] (s : Finset R) (hs : (s : Set R) ⊆ P) (P' : Ideal (R ⧸ Ideal.span (s : Set R)))
    [P'.IsPrime] (hP : P'.comap (Ideal.Quotient.mk _) = P) :
    (maximalIdeal (Localization.AtPrime P)).spanFinrank ≤
      s.card + (maximalIdeal (Localization.AtPrime P')).spanFinrank := by
  classical
  haveI : IsNoetherianRing (Localization.AtPrime P') :=
    IsLocalization.isNoetherianRing P'.primeCompl (Localization.AtPrime P') inferInstance
  obtain ⟨T, hTcard, hTspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (Localization.AtPrime P')))
  choose num hnum using fun t : (Localization.AtPrime P') => IsLocalization.surj P'.primeCompl t
  choose lift hlift using
    fun t : (Localization.AtPrime P') => Ideal.Quotient.mk_surjective (num t).1
  let G : Finset R := T.image lift ∪ s
  have hTm : ∀ t ∈ T, t ∈ maximalIdeal (Localization.AtPrime P') :=
    fun t ht => hTspan ▸ Submodule.subset_span ht
  have hnumP : ∀ t ∈ T, (num t).1 ∈ P' := by
    intro t ht
    have : algebraMap _ (Localization.AtPrime P') (num t).1 ∈
        maximalIdeal (Localization.AtPrime P') := by
      rw [← hnum]; exact Ideal.mul_mem_right _ _ (hTm t ht)
    rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P') P'] at this
  have hGP : (G : Set R) ⊆ P := by
    intro x hx
    simp only [G, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hx
    rcases hx with ⟨t, ht, rfl⟩ | hx
    · show lift t ∈ P
      rw [← hP, Ideal.mem_comap, hlift]; exact hnumP t ht
    · exact hs hx
  have hspan : maximalIdeal (Localization.AtPrime P') =
      (Ideal.span ((fun t => (num t).1) '' (T : Set (Localization.AtPrime P')))).map
        (algebraMap _ (Localization.AtPrime P')) := by
    rw [Ideal.map_span, ← hTspan]
    apply le_antisymm
    · change Ideal.span (T : Set (Localization.AtPrime P')) ≤ _
      rw [Ideal.span_le]
      intro t ht
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P') (num t).2
      have : t = algebraMap _ (Localization.AtPrime P') (num t).1 * ↑u⁻¹ := by
        rw [← hnum, ← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [← hnum]
      exact Ideal.mul_mem_right _ _ (Submodule.subset_span ht)
  have key : maximalIdeal (Localization.AtPrime P) =
      Ideal.span (algebraMap R (Localization.AtPrime P) '' (G : Set R)) := by
    apply le_antisymm
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_span,
        Ideal.map_le_iff_le_comap]
      intro x hx
      have hx' : algebraMap _ (Localization.AtPrime P')
          (Ideal.Quotient.mk (Ideal.span (s : Set R)) x) ∈
            maximalIdeal (Localization.AtPrime P') := by
        rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P') P',
          ← Ideal.mem_comap, hP]
        exact hx
      rw [hspan, IsLocalization.mem_map_algebraMap_iff P'.primeCompl] at hx'
      obtain ⟨⟨⟨y, hy⟩, w⟩, hyw⟩ := hx'
      rw [← map_mul, IsLocalization.eq_iff_exists P'.primeCompl] at hyw
      obtain ⟨c, hc⟩ := hyw
      obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective
        ((c : R ⧸ Ideal.span (s : Set R)) * (w : R ⧸ Ideal.span (s : Set R)))
      have heP : e ∉ P := by
        rw [← hP, Ideal.mem_comap, he]
        exact (P'.primeCompl.mul_mem c.2 w.2 :)
      have hmem : Ideal.Quotient.mk (Ideal.span (s : Set R)) (e * x) ∈
          (Ideal.span (lift '' (T : Set (Localization.AtPrime P')))).map
            (Ideal.Quotient.mk (Ideal.span (s : Set R))) := by
        rw [Ideal.map_span, Set.image_image]
        simp only [hlift]
        have h3 : Ideal.Quotient.mk (Ideal.span (s : Set R)) (e * x) =
            (c : R ⧸ Ideal.span (s : Set R)) * y := by
          rw [map_mul, he, ← hc]; ring
        rw [h3]
        exact Ideal.mul_mem_left _ _ hy
      rw [Ideal.mem_quotient_iff_mem_sup, ← Ideal.span_union] at hmem
      have hG : Ideal.span (lift '' (T : Set (Localization.AtPrime P')) ∪ s) =
          Ideal.span (G : Set R) := by
        simp [G]
      rw [hG] at hmem
      have h2 := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime P)) hmem
      rw [map_mul] at h2
      rw [Ideal.mem_comap]
      obtain ⟨u, hu⟩ :=
        IsLocalization.map_units (Localization.AtPrime P) (⟨e, heP⟩ : P.primeCompl)
      have : algebraMap R (Localization.AtPrime P) x =
          ↑u⁻¹ * (algebraMap R (Localization.AtPrime P) e * algebraMap R _ x) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ h2
    · rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hGP hg)
  rw [key]
  calc (Ideal.span (algebraMap R (Localization.AtPrime P) '' (G : Set R))).spanFinrank
      ≤ (algebraMap R (Localization.AtPrime P) '' (G : Set R)).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (G.finite_toSet.image _)
    _ ≤ (G : Set R).ncard := Set.ncard_image_le G.finite_toSet
    _ = G.card := Set.ncard_coe_finset G
    _ ≤ (T.image lift).card + s.card := Finset.card_union_le _ _
    _ ≤ T.card + s.card := by gcongr; exact Finset.card_image_le
    _ = s.card + (maximalIdeal (Localization.AtPrime P')).spanFinrank := by
        rw [hTcard, add_comm]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.natCast_le_of_dimension_bounds {a c f m : ℕ} {hP hB hQ hP' : ℕ∞} (h1 : a ≤ c + f) (hc : c ≤ m)
    (h2 : ((f : ℕ) : WithBot ℕ∞) = ((hP' : ℕ∞) : WithBot ℕ∞)) (h3 : hP' ≤ hQ) (h4 : hP = hB + hQ)
    (h5 : hB = m) : ((a : ℕ) : WithBot ℕ∞) ≤ ((hP : ℕ∞) : WithBot ℕ∞) := by
  have h2' : (f : ℕ∞) = hP' := by exact_mod_cast h2
  have : (a : ℕ∞) ≤ hP := by
    calc (a : ℕ∞) ≤ (c : ℕ∞) + f := by exact_mod_cast h1
      _ ≤ m + hQ := add_le_add (by exact_mod_cast hc) (h2' ▸ h3)
      _ = hP := by rw [h4, h5]
  exact_mod_cast this

end

end Desingularization.FunctorialResolution.SquareRootCharts.Regularity.DimensionBounds
