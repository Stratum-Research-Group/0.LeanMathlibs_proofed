import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.RegularLocalRingQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RegularOfFiniteProjectiveDimension
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncGeneralization

lemma exists_nat_eq_of_le_natCast_of_ne_bot {a : WithBot ℕ∞} {s : ℕ} (h : a ≤ (s : WithBot ℕ∞)) (hb : a ≠ ⊥) : ∃ d : ℕ, a = d := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd rfl hb
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h (by rw [← WithBot.coe_natCast, WithBot.coe_le_coe]; simp)
    | coe d => exact ⟨d, by norm_cast⟩

theorem isRegularLocalRing_quotient_span_spanFinrank_eq {O : Type u} [CommRing O] [IsRegularLocalRing O] {n : ℕ} {z : Fin n → O}
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z) (K : Finset (Fin n)) :
    ∃ _ : IsRegularLocalRing (O ⧸ Ideal.span (z '' (K : Set (Fin n)))),
      (maximalIdeal O).spanFinrank =
        (maximalIdeal (O ⧸ Ideal.span (z '' (K : Set (Fin n))))).spanFinrank + K.card := by
  classical
  set I := Ideal.span (z '' (K : Set (Fin n))) with hI
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => hz.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hIm : I ≤ maximalIdeal O := Ideal.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact hzm k)
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top hIm
  haveI : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIt
  haveI : IsLocalRing (O ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmq : maximalIdeal (O ⧸ I) = (maximalIdeal O).map (Ideal.Quotient.mk I) :=
    Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient.maximalIdeal_quotient_eq_map I
  set S : Set (O ⧸ I) := (fun k => Ideal.Quotient.mk I (z k)) '' ((Kᶜ : Finset (Fin n)) : Set (Fin n)) with hSdef
  have hS : maximalIdeal (O ⧸ I) = Ideal.span S := by
    rw [hmq, ← hz.1, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      by_cases hk : k ∈ K
      · rw [Ideal.Quotient.eq_zero_iff_mem.2 (show z k ∈ I from Ideal.subset_span ⟨k, hk, rfl⟩)]; exact zero_mem _
      · exact Ideal.subset_span ⟨k, by simpa using hk, rfl⟩
    · refine Ideal.span_mono ?_
      rintro _ ⟨k, -, rfl⟩
      exact ⟨z k, ⟨k, rfl⟩, rfl⟩
  have hKn : K.card ≤ n := by simpa using K.card_le_univ
  have hs : (maximalIdeal (O ⧸ I)).spanFinrank + K.card ≤ n := by
    have h1 : (maximalIdeal (O ⧸ I)).spanFinrank ≤ (Kᶜ).card := by
      rw [hS]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite
        (((Kᶜ : Finset (Fin n)).finite_toSet).image _)).trans ?_
      exact (Set.ncard_image_le (Finset.finite_toSet _)).trans (le_of_eq (Set.ncard_coe_finset _))
    rw [Finset.card_compl, Fintype.card_fin] at h1
    omega
  have hdim : ringKrullDim O ≤ ringKrullDim (O ⧸ I) + K.card := by
    have h0 := ringKrullDim_le_ringKrullDim_quotient_add_encard (z '' (K : Set (Fin n))) (by
      rintro _ ⟨k, -, rfl⟩
      rw [Ring.jacobson_eq_sInf_isMaximal]
      refine (Submodule.mem_sInf).mpr fun J hJ => ?_
      rw [IsLocalRing.eq_maximalIdeal hJ]; exact hzm k)
    refine h0.trans ?_
    have h2 : (z '' (K : Set (Fin n))).encard ≤ K.card :=
      (Set.encard_image_le _ _).trans (le_of_eq (Set.encard_coe_eq_coe_finsetCard K))
    gcongr
    exact_mod_cast h2
  set s := (maximalIdeal (O ⧸ I)).spanFinrank with hsdef
  have hd : ringKrullDim (O ⧸ I) ≤ s := ringKrullDim_le_spanFinrank_maximalIdeal (O ⧸ I)
  have hb : ringKrullDim (O ⧸ I) ≠ ⊥ := by
    intro h
    have h0 := ringKrullDim_nonneg_of_nontrivial (R := O ⧸ I)
    rw [h] at h0
    exact absurd h0 (by simp)
  obtain ⟨d, hd'⟩ := exists_nat_eq_of_le_natCast_of_ne_bot hd hb
  rw [hd'] at hd hdim
  rw [← hz.2] at hdim
  have hdn : n ≤ d + K.card := by exact_mod_cast hdim
  have hds : d ≤ s := by exact_mod_cast hd
  have hreg : IsRegularLocalRing (O ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (by rw [hd']; exact_mod_cast (by omega : s ≤ d))
  refine ⟨hreg, ?_⟩
  have hO : ((maximalIdeal O).spanFinrank : WithBot ℕ∞) = n := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal, hz.2]
  have hO' : (maximalIdeal O).spanFinrank = n := by exact_mod_cast hO
  omega

noncomputable def quotientToQuotientMap {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] (I : Ideal O) :
    O ⧸ I →+* O' ⧸ I.map (algebraMap O O') :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp (algebraMap O O'))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha))

theorem quotientToQuotientMap_mk {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] (I : Ideal O) (a : O) :
    quotientToQuotientMap (O' := O') I (Ideal.Quotient.mk I a) = Ideal.Quotient.mk _ (algebraMap O O' a) := rfl

theorem isLocalization_quotient_map_atPrime {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] (q : Ideal O) [hq : q.IsPrime]
    [IsLocalization.AtPrime O' q] (I : Ideal O) [I.IsPrime] (hle : I ≤ q) :
    letI := (quotientToQuotientMap (O' := O') I).toAlgebra
    haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
    IsLocalization (q.map (Ideal.Quotient.mk I)).primeCompl (O' ⧸ I.map (algebraMap O O')) := by
  letI := (quotientToQuotientMap (O' := O') I).toAlgebra
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
  have hmem : ∀ a : O, Ideal.Quotient.mk I a ∈ (q.map (Ideal.Quotient.mk I)).primeCompl ↔ a ∉ q := fun a => by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_quotient_iff_mem hle]
  have hdq : Disjoint (q.primeCompl : Set O) I := Set.disjoint_left.2 fun a ha ha' => ha (hle ha')
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∉ q := (hmem a).1 hx
    exact (IsLocalization.map_units O' (⟨a, ha⟩ : q.primeCompl)).map (Ideal.Quotient.mk _)
  · intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj q.primeCompl r
    refine ⟨(Ideal.Quotient.mk I a, ⟨Ideal.Quotient.mk I s, (hmem s).2 s.2⟩), ?_⟩
    change Ideal.Quotient.mk _ r * quotientToQuotientMap I (Ideal.Quotient.mk I s) = quotientToQuotientMap I (Ideal.Quotient.mk I a)
    rw [quotientToQuotientMap_mk, quotientToQuotientMap_mk, ← map_mul, hr]
  · intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change quotientToQuotientMap (O' := O') I (Ideal.Quotient.mk I a) = quotientToQuotientMap I (Ideal.Quotient.mk I b) at h
    rw [quotientToQuotientMap_mk, quotientToQuotientMap_mk, Ideal.Quotient.eq, ← map_sub] at h
    have e := IsLocalization.under_map_of_isPrime_disjoint q.primeCompl O' (I := I) ‹_› hdq
    have hab : a - b ∈ I := by rw [← e]; exact h
    refine ⟨1, ?_⟩
    rw [Ideal.Quotient.eq.2 hab]

theorem isRegularLocalRing_quotient_map_of_localization {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] (q : Ideal O) [q.IsPrime]
    [IsLocalization.AtPrime O' q] (I : Ideal O) [I.IsPrime] (hle : I ≤ q)
    (h : haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
      IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk I)))) :
    IsRegularLocalRing (O' ⧸ I.map (algebraMap O O')) := by
  letI := (quotientToQuotientMap (O' := O') I).toAlgebra
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
  haveI := isLocalization_quotient_map_atPrime (O' := O') q I hle
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (q.map (Ideal.Quotient.mk I)).primeCompl
    (Localization.AtPrime (q.map (Ideal.Quotient.mk I))) (O' ⧸ I.map (algebraMap O O'))).toRingEquiv

theorem height_add_ringKrullDim_quotient_le {R : Type u} [CommRing R] (J : Ideal R) [hJ : J.IsPrime] :
    (J.height : WithBot ℕ∞) + ringKrullDim (R ⧸ J) ≤ ringKrullDim R := by
  let p : PrimeSpectrum R := ⟨J, hJ⟩
  haveI : Nonempty (PrimeSpectrum R) := ⟨p⟩
  have hZ : PrimeSpectrum.zeroLocus (R := R) (J : Set R) = Set.Ici p := by
    ext x
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_Ici, ← PrimeSpectrum.asIdeal_le_asIdeal]
  have h1 : ringKrullDim (R ⧸ J) = Order.coheight p := by
    rw [ringKrullDim_quotient, hZ, Order.coheight_eq_krullDim_Ici]
  have h2 : J.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
  rw [h1, h2]
  show _ ≤ Order.krullDim (PrimeSpectrum R)
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_iSup (fun a : PrimeSpectrum R => Order.height a + Order.coheight a) p

theorem exists_maximalIdeal_eq_sup_span_of_isRegularLocalRing {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) [hreg : IsRegularLocalRing (R ⧸ I)] :
    ∃ (e : ℕ) (z : Fin e → R), ringKrullDim (R ⧸ I) = (e : WithBot ℕ∞) ∧
      maximalIdeal R = I ⊔ Ideal.span (Set.range z) := by
  classical
  have hfg : (maximalIdeal (R ⧸ I)).FG := (IsNoetherian.noetherian _)
  obtain ⟨s, hcard, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  choose pre hpre using hsurj
  let z : Fin s.card → R := fun j => pre (s.equivFin.symm j)
  refine ⟨s.card, z, ?_, ?_⟩
  · rw [hcard, IsRegularLocalRing.spanFinrank_maximalIdeal]
  · have hloc : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have hcomap : (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal R :=
      IsLocalRing.maximalIdeal_comap _
    have hmap : (Ideal.span (Set.range z)).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
      rw [Ideal.map_span, ← hs, ← Set.range_comp]
      congr 1
      ext w; constructor
      · rintro ⟨j, rfl⟩; simp [z, hpre]
      · intro hw; exact ⟨s.equivFin ⟨w, hw⟩, by simp [z, hpre]⟩
    rw [← hcomap, ← hmap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncGeneralization
