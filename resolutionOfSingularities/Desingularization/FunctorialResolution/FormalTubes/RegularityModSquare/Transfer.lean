import Desingularization.FunctorialResolution.FormalTubes.RegularityConditions
universe u

open IsLocalRing nonZeroDivisors

namespace Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare

theorem spanFinrank_maximalIdeal_quotient_of_le_sq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≤ maximalIdeal R ^ 2) [IsLocalRing (R ⧸ I)] :
    (maximalIdeal (R ⧸ I)).spanFinrank = (maximalIdeal R).spanFinrank := by
  have hIm : I ≤ maximalIdeal R := hI.trans (Ideal.pow_le_self two_ne_zero)
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨z, hz⟩ := hu.exists_right_inv
      obtain ⟨z', rfl⟩ := hsurj z
      have h1 : x * z' - 1 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hz, sub_self]
      have h2 : x * z' ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hx
      have h3 : (1 : R) ∈ maximalIdeal R := by
        have := Ideal.sub_mem _ h2 (hIm h1)
        simpa using this
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h3)
    · intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      apply Ideal.mem_map_of_mem
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((mem_maximalIdeal _).1 hy) (hu.map _)
  apply le_antisymm
  · rw [← hmax]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  · classical
    obtain ⟨s, hs_card, hs_span⟩ :=
      (IsNoetherian.noetherian (maximalIdeal (R ⧸ I))).exists_span_finset_card_eq_spanFinrank
    let g := Function.surjInv hsurj
    have hg : ∀ y, Ideal.Quotient.mk I (g y) = y := Function.surjInv_eq hsurj
    have hmt : maximalIdeal R = Ideal.span ((s.image g : Finset R) : Set R) := by
      apply le_antisymm
      · apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
          (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm)
        intro x hx
        have hx' : Ideal.Quotient.mk I x ∈
            (Ideal.span ((s.image g : Finset R) : Set R)).map (Ideal.Quotient.mk I) := by
          rw [Ideal.map_span, Finset.coe_image, ← Set.image_comp]
          have : (⇑(Ideal.Quotient.mk I) ∘ g) '' (s : Set (R ⧸ I)) = s := by
            conv_rhs => rw [← Set.image_id (s : Set (R ⧸ I))]
            exact Set.image_congr (fun y _ => hg y)
          rw [this]
          change _ ∈ Submodule.span (R ⧸ I) (s : Set (R ⧸ I))
          rw [hs_span, ← hmax]
          exact Ideal.mem_map_of_mem _ hx
        rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot,
          Ideal.mk_ker] at hx'
        have hle : I ≤ maximalIdeal R • maximalIdeal R := by
          rw [Ideal.smul_eq_mul, ← pow_two]
          exact hI
        exact sup_le_sup_left hle _ hx'
      · rw [Ideal.span_le]
        intro z hz
        rw [Finset.coe_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hym : y ∈ maximalIdeal (R ⧸ I) := by
          rw [← hs_span]
          exact Submodule.subset_span hy
        rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        apply (mem_maximalIdeal _).1 hym
        rw [← hg y]
        exact hu.map _
    calc (maximalIdeal R).spanFinrank
        = (Ideal.span ((s.image g : Finset R) : Set R)).spanFinrank := by rw [← hmt]
      _ ≤ ((s.image g : Finset R) : Set R).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)
      _ = (s.image g).card := Set.ncard_coe_finset _
      _ ≤ s.card := Finset.card_image_le
      _ = (maximalIdeal (R ⧸ I)).spanFinrank := hs_card

noncomputable def quotientEquivOfComap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (I : Ideal A) (J : Ideal B) (h : J.comap φ = I) (hs : ∀ b, ∃ a, b - φ a ∈ J) :
    A ⧸ I ≃+* B ⧸ J :=
  RingEquiv.ofBijective (Ideal.quotientMap J φ h.ge) ⟨Ideal.quotientMap_injective' h.le, by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hs b
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← neg_sub]
    exact J.neg_mem ha⟩

theorem isRegularLocalRing_iff_of_mod_sq {R R' : Type*} [CommRing R] [CommRing R'] [IsLocalRing R]
    [IsLocalRing R'] [IsNoetherianRing R] [IsNoetherianRing R'] (φ : R →+* R') (x : R)
    (hx : x ∈ R⁰) (hx' : φ x ∈ R'⁰) (hxm : x ∈ maximalIdeal R) (hxm' : φ x ∈ maximalIdeal R')
    (hs : ∀ y : R', ∃ r : R, y - φ r ∈ Ideal.span {φ x ^ 2})
    (hi : ∀ r : R, φ r ∈ Ideal.span {φ x ^ 2} → r ∈ Ideal.span {x ^ 2}) :
    IsRegularLocalRing R ↔ IsRegularLocalRing R' := by
  set I : Ideal R := Ideal.span {x ^ 2} with hIdef
  set J : Ideal R' := Ideal.span {φ x ^ 2} with hJdef
  have hcomap : J.comap φ = I := by
    apply le_antisymm
    · intro r hr
      exact hi r hr
    · rw [hIdef, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow]
      exact Ideal.subset_span rfl
  have hIm : I ≤ maximalIdeal R ^ 2 := by
    rw [hIdef, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Ideal.pow_mem_pow hxm 2
  have hJm : J ≤ maximalIdeal R' ^ 2 := by
    rw [hJdef, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Ideal.pow_mem_pow hxm' 2
  have hItop : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top
    (top_le_iff.1 (h ▸ hIm.trans (Ideal.pow_le_self two_ne_zero)))
  have hJtop : J ≠ ⊤ := fun h => (maximalIdeal.isMaximal R').ne_top
    (top_le_iff.1 (h ▸ hJm.trans (Ideal.pow_le_self two_ne_zero)))
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hItop
  haveI : Nontrivial (R' ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJtop
  haveI : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : IsLocalRing (R' ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let e : R ⧸ I ≃+* R' ⧸ J := quotientEquivOfComap φ I J hcomap hs
  have hsp : (maximalIdeal R).spanFinrank = (maximalIdeal R').spanFinrank := by
    rw [← spanFinrank_maximalIdeal_quotient_of_le_sq I hIm,
      ← spanFinrank_maximalIdeal_quotient_of_le_sq J hJm,
      ← IsLocalRing.map_ringEquiv_maximalIdeal e, Ideal.spanFinrank_map_eq_of_ringEquiv]
  have hx2 : x ^ 2 ∈ R⁰ := pow_mem hx 2
  have hx2' : φ x ^ 2 ∈ R'⁰ := pow_mem hx' 2
  have hd : ringKrullDim R = ringKrullDim R' := by
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx2
        (Ideal.pow_mem_of_mem _ hxm 2 two_pos),
      ← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx2'
        (Ideal.pow_mem_of_mem _ hxm' 2 two_pos),
      ringKrullDim_eq_of_ringEquiv e]
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, hsp, hd]

theorem isRegularLocalRing_localization_iff_of_mod_sq {S S' : Type*} [CommRing S] [CommRing S'] [IsNoetherianRing S]
    [IsNoetherianRing S'] (f : S →+* S') (t : S) (ht : t ∈ S⁰) (ht' : f t ∈ S'⁰)
    (hs : ∀ x : S', ∃ s : S, x - f s ∈ Ideal.span {f t ^ 2})
    (hi : ∀ s : S, f s ∈ Ideal.span {f t ^ 2} → s ∈ Ideal.span {t ^ 2})
    (Q : Ideal S) [Q.IsPrime] (Q' : Ideal S') [Q'.IsPrime] (hQ : Q = Q'.comap f)
    (htQ : f t ∈ Q') :
    IsRegularLocalRing (Localization.AtPrime Q) ↔ IsRegularLocalRing (Localization.AtPrime Q') := by
  have hφx : Localization.localRingHom Q Q' f hQ (algebraMap S (Localization.AtPrime Q) t) =
      algebraMap S' (Localization.AtPrime Q') (f t) := Localization.localRingHom_to_map _ _ _ _ _
  have htQ0 : t ∈ Q := by rw [hQ]; exact htQ
  set J0 : Ideal S' := Ideal.span {f t ^ 2} with hJ0
  have hJ : Ideal.span {Localization.localRingHom Q Q' f hQ (algebraMap S (Localization.AtPrime Q) t) ^ 2} =
      J0.map (algebraMap S' (Localization.AtPrime Q')) := by
    rw [hφx, hJ0, Ideal.map_span, Set.image_singleton, map_pow]
  have hI : Ideal.span {algebraMap S (Localization.AtPrime Q) t ^ 2} =
      (Ideal.span {t ^ 2}).map (algebraMap S (Localization.AtPrime Q)) := by
    rw [Ideal.map_span, Set.image_singleton, map_pow]
  have hJ0Q' : J0 ≤ Q' := by
    rw [hJ0, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Ideal.pow_mem_of_mem Q' htQ 2 two_pos
  have helper : ∀ (u : S') (s : S), u ∉ Q' → u - f s ∈ J0 → s ∈ Q.primeCompl := by
    intro u s hu hus hsQ
    apply hu
    have h1 : f s ∈ Q' := by
      rw [hQ] at hsQ
      exact hsQ
    have h2 := Q'.add_mem (hJ0Q' hus) h1
    simpa using h2
  refine isRegularLocalRing_iff_of_mod_sq (Localization.localRingHom Q Q' f hQ)
    (algebraMap S (Localization.AtPrime Q) t) ?_ ?_ ?_ ?_ ?_ ?_
  · exact IsLocalization.map_nonZeroDivisors_le Q.primeCompl _ (Submonoid.mem_map_of_mem _ ht)
  · rw [hφx]
    exact IsLocalization.map_nonZeroDivisors_le Q'.primeCompl _ (Submonoid.mem_map_of_mem _ ht')
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q t).2 htQ0
  · rw [hφx]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q' (f t)).2 htQ
  · intro y
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Q'.primeCompl y
    obtain ⟨sa, hsa⟩ := hs a
    obtain ⟨sb, hsb⟩ := hs b
    have hsbQ : sb ∈ Q.primeCompl := helper b sb b.2 hsb
    refine ⟨IsLocalization.mk' (Localization.AtPrime Q) sa ⟨sb, hsbQ⟩, ?_⟩
    rw [Localization.localRingHom_mk', ← IsLocalization.mk'_sub, hJ,
      IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨1, Q'.primeCompl.one_mem, ?_⟩
    rw [one_mul]
    show a * f sb - f sa * (b : S') ∈ J0
    have : a * f sb - f sa * (b : S') = (a - f sa) * f sb - f sa * ((b : S') - f sb) := by ring
    rw [this]
    exact J0.sub_mem (J0.mul_mem_right _ hsa) (J0.mul_mem_left _ hsb)
  · intro r hr
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl r
    rw [Localization.localRingHom_mk', hJ, IsLocalization.mk'_mem_map_algebraMap_iff] at hr
    obtain ⟨u, hu, hua⟩ := hr
    obtain ⟨su, hsu⟩ := hs u
    have hsuQ := helper u su hu hsu
    have h1 : f (su * a) ∈ J0 := by
      have : f (su * a) = u * f a - (u - f su) * f a := by rw [map_mul]; ring
      rw [this]
      exact J0.sub_mem hua (J0.mul_mem_right _ hsu)
    have h2 := hi _ h1
    rw [hI, IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨su, hsuQ, h2⟩

theorem _root_.Desingularization.FunctorialResolution.FormalTubes.regularity_transfer_mod_sq : Desingularization.FunctorialResolution.FormalTubes.RegularityTransferModSquare.{u} := by
  intro S S' _ _ _ _ f t ht ht' hs hi Q' _ htQ
  exact (isRegularLocalRing_localization_iff_of_mod_sq f t ht ht' hs hi (Q'.comap f) Q' rfl htQ).symm

end Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare
