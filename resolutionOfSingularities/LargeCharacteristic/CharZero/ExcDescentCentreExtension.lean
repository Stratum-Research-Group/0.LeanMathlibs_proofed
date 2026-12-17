import LargeCharacteristic.Excellent.Descent.DescentTheorem
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.ClassDDBaseChange
import LargeCharacteristic.CharZero.ClassDDSemicontinuity
import LargeCharacteristic.CharZero.ExcDescentCompletion
import LargeCharacteristic.CharZero.ExcDescentStep
import LargeCharacteristic.CharZero.ExcDescentLowerDimension
import LargeCharacteristic.CharZero.ExcFormalFibre
import LargeCharacteristic.Excellent.Descent.Localize
import LargeCharacteristic.Descent.Localize
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.LocalInvariant.Completion

set_option linter.style.haveILetI false

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent

namespace LargeCharacteristic.CharZero

section CompletionMap

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

private lemma czLocalizationCentre_pow_le (ρ : A →+* B) [IsLocalHom ρ] (n : ℕ) :
    maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap ρ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ρ) n

private def czLocalizationCentre_level (ρ : A →+* B) [IsLocalHom ρ] (n : ℕ) :
    AdicCompletion (maximalIdeal A) A →+* B ⧸ maximalIdeal B ^ n :=
  (Ideal.quotientMap (maximalIdeal B ^ n) ρ (czLocalizationCentre_pow_le ρ n)).comp
    (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom

private lemma czLocalizationCentre_level_compat (ρ : A →+* B) [IsLocalHom ρ] {m n : ℕ}
    (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal B) hle).comp (czLocalizationCentre_level ρ n) =
      czLocalizationCentre_level ρ m := by
  ext x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal A) A x
  have h := s.property hle
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  simp only [RingHom.comp_apply, czLocalizationCentre_level, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  have h' : s.val n - s.val m ∈ maximalIdeal A ^ m := by
    have := neg_mem h
    rwa [neg_sub] at this
  exact czLocalizationCentre_pow_le ρ m h'

private def czLocalizationCentre_map (ρ : A →+* B) [IsLocalHom ρ] :
    AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal B) B :=
  AdicCompletion.liftRingHom (maximalIdeal B) (czLocalizationCentre_level ρ)
    (fun hle => czLocalizationCentre_level_compat ρ hle)

private lemma czLocalizationCentre_map_comp (ρ : A →+* B) [IsLocalHom ρ] :
    (czLocalizationCentre_map ρ).comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
      (algebraMap B (AdicCompletion (maximalIdeal B) B)).comp ρ := by
  refine RingHom.ext fun x => ?_
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [RingHom.comp_apply, czLocalizationCentre_map, AdicCompletion.evalₐ_liftRingHom,
    czLocalizationCentre_level, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]

private lemma czLocalizationCentre_comap_map (f : A →+* B) [IsLocalHom f] (hf : f.Flat)
    (I : Ideal A) : (I.map f).comap f = I := by
  let _ := f.toAlgebra
  have : Module.Flat A B := hf
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

end CompletionMap

section MapIdeal

private theorem czMapIdeal_mem_map_of_mul_mem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [IsNoetherianRing R] {I J : Ideal R} {a : R}
    (hJ : ∀ c, a * c ∈ I → c ∈ J) {y : S}
    (hy : algebraMap R S a * y ∈ I.map (algebraMap R S)) : y ∈ J.map (algebraMap R S) := by
  classical
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp (IsNoetherian.noetherian I)
  have hy' := hy
  rw [← hv, Ideal.map_span, ← Set.range_comp] at hy'
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun (R := S)).mp hy'
  simp only [smul_eq_mul, Function.comp_apply] at hz
  let f : Option (Fin n) → R := fun o => o.elim a (fun i => -(v i))
  let x : Option (Fin n) → S := fun o => o.elim y z
  have hsum : ∑ i, algebraMap R S (v i) * z i = algebraMap R S a * y := by
    rw [← hz]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hrel : ∑ o, f o • x o = 0 := by
    simp only [Fintype.sum_option, f, x, Option.elim, Algebra.smul_def, map_neg, neg_mul,
      Finset.sum_neg_distrib, hsum, add_neg_cancel]
  obtain ⟨k, A, Y, hx, hA⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) (f := f) (x := x) hrel
  have hyY : y = ∑ j, A none j • Y j := hx none
  rw [hyY]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hJ _ ?_))
  have h1 := hA j
  simp only [Fintype.sum_option, f, Option.elim, neg_mul, Finset.sum_neg_distrib] at h1
  have h2 : a * A none j = ∑ i, v i * A (some i) j := by linear_combination h1
  rw [h2]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
  rw [← hv]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem czMapIdeal_saturated {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (Q : Ideal S) [hQ : Q.IsPrime]
    (hPQ : P.map (algebraMap R S) = Q) (I : Ideal R) (hI : I.IsPrimary) (hIr : I.radical = P)
    (y s : S) (hs : s ∉ Q) (hsy : s * y ∈ I.map (algebraMap R S)) :
    y ∈ I.map (algebraMap R S) := by
  classical
  induction I using WellFoundedGT.induction generalizing y s with
  | _ I ih =>
  have hIP : I ≤ P := hIr ▸ Ideal.le_radical
  by_cases hEq : I = P
  · subst hEq
    rw [hPQ] at hsy ⊢
    exact (hQ.mem_or_mem hsy).resolve_left hs
  obtain ⟨hItop, hImem⟩ := Ideal.isPrimary_iff.mp hI

  have hex : ∃ N, P ^ N ≤ I := by
    obtain ⟨N, hN⟩ := I.exists_radical_pow_le_of_fg (hIr ▸ IsNoetherian.noetherian P)
    exact ⟨N, hIr ▸ hN⟩
  set N := Nat.find hex with hNdef
  have hN : P ^ N ≤ I := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top, top_le_iff] at hN
    exact hItop hN
  have hN1 : N ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hN
    exact hEq (le_antisymm hIP hN)
  have hNm : ¬ P ^ (N - 1) ≤ I := Nat.find_min hex (by omega)
  obtain ⟨a, haN, haI⟩ := Set.not_subset.mp hNm
  have haP : a ∈ P := Ideal.pow_le_self (by omega) haN
  have hPa : ∀ c ∈ P, c * a ∈ I := by
    intro c hc
    apply hN
    have : N = (N - 1) + 1 := by omega
    rw [this, pow_succ']
    exact Ideal.mul_mem_mul hc haN

  set K : Ideal R := I ⊔ Ideal.span {a} with hK
  set I' : Ideal R := (K.map (algebraMap R (Localization.AtPrime P))).comap
    (algebraMap R (Localization.AtPrime P)) with hI'
  have hmemI' : ∀ c, c ∈ I' ↔ ∃ m ∈ P.primeCompl, m * c ∈ K := fun c =>
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ K c
  have hKP : K ≤ P := sup_le hIP ((Ideal.span_singleton_le_iff_mem _).mpr haP)
  have hradK : (K.map (algebraMap R (Localization.AtPrime P))).radical =
      maximalIdeal (Localization.AtPrime P) := by
    apply le_antisymm
    · rw [(maximalIdeal.isMaximal _).isPrime.radical_le_iff,
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hKP
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact (Ideal.map_mono hIr.ge).trans
        ((Ideal.map_radical_le _).trans (Ideal.radical_mono (Ideal.map_mono le_sup_left)))
  have hI'prim : I'.IsPrimary :=
    (Ideal.isPrimary_of_isMaximal_radical (hradK ▸ maximalIdeal.isMaximal _)).comap _
  have hI'rad : I'.radical = P := by
    rw [hI', ← Ideal.comap_radical, hradK]
    exact Localization.AtPrime.under_maximalIdeal
  have hII' : I < I' := by
    refine lt_of_le_of_ne (fun c hc => (hmemI' c).mpr ⟨1, P.primeCompl.one_mem, ?_⟩) ?_
    · rw [one_mul]; exact (le_sup_left : I ≤ K) hc
    · intro h
      apply haI
      rw [h, SetLike.mem_coe, hmemI']
      exact ⟨1, P.primeCompl.one_mem, by
        rw [one_mul]; exact (le_sup_right : Ideal.span {a} ≤ K) (Ideal.mem_span_singleton_self a)⟩

  have hyI' : y ∈ I'.map (algebraMap R S) :=
    ih I' hII' hI'prim hI'rad y s hs (Ideal.map_mono hII'.le hsy)

  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp (IsNoetherian.noetherian I')
  choose m hm hmv using fun i => (hmemI' (v i)).mp (hv ▸ Ideal.subset_span ⟨i, rfl⟩)
  set u := ∏ i, m i with hu
  have huP : u ∈ P.primeCompl := Submonoid.prod_mem _ fun i _ => hm i
  have huK : ∀ c ∈ I', u * c ∈ K := by
    intro c hc
    rw [← hv] at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hu, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hmv i)
    | zero => rw [mul_zero]; exact K.zero_mem
    | add x z _ _ hx hz => rw [mul_add]; exact K.add_mem hx hz
    | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  have huy : algebraMap R S u * y ∈ K.map (algebraMap R S) := by
    have hle : ∀ w ∈ I'.map (algebraMap R S), algebraMap R S u * w ∈ K.map (algebraMap R S) := by
      intro w hw
      rw [Ideal.map] at hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ (huK c hc)
      | zero => rw [mul_zero]; exact Ideal.zero_mem _
      | add x z _ _ hx hz => rw [mul_add]; exact Ideal.add_mem _ hx hz
      | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
    exact hle y hyI'
  rw [hK, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at huy
  obtain ⟨i, hi, t, ht, hit⟩ := Submodule.mem_sup.mp huy
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp ht

  have haz : algebraMap R S a * (s * z) ∈ I.map (algebraMap R S) := by
    have h1 : s * (algebraMap R S u * y) ∈ I.map (algebraMap R S) := by
      rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ hsy
    have h2 : algebraMap R S a * (s * z) = s * (algebraMap R S u * y) - s * i := by
      rw [← hit]; ring
    rw [h2]
    exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ hi)
  have hsz : s * z ∈ Q := by
    rw [← hPQ]
    refine czMapIdeal_mem_map_of_mul_mem (fun c hc => ?_) haz
    rcases hImem hc with h | h
    · exact absurd h haI
    · exact hIr ▸ h
  have hz : z ∈ Q := (hQ.mem_or_mem hsz).resolve_left hs
  have hzI : z * algebraMap R S a ∈ I.map (algebraMap R S) := by
    have hle : P * Ideal.span {a} ≤ I := by
      rw [Ideal.mul_le]
      intro c hc w hw
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ (hPa c hc)
    apply Ideal.map_mono hle
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hPQ]
    exact Ideal.mul_mem_mul hz (Ideal.mem_span_singleton_self _)
  have huyI : algebraMap R S u * y ∈ I.map (algebraMap R S) := by
    rw [← hit]; exact Ideal.add_mem _ hi hzI
  refine czMapIdeal_mem_map_of_mul_mem (fun c hc => ?_) huyI
  rcases hImem (by rwa [mul_comm] at hc) with h | h
  · exact h
  · exact absurd (hIr ▸ h) huP

end MapIdeal

section CentreMap

private theorem czCentreMap_le_pred {x : WithBot ℕ∞} {n : ℕ} (h : x < (n : WithBot ℕ∞)) :
    x ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a =>
      have ha : a < n := by exact_mod_cast h
      have h2 : (a : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      have h3 := WithBot.coe_le_coe.mpr h2
      rwa [WithBot.coe_natCast] at h3

private theorem czCentreMap_one_le_dim {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] (h : maximalIdeal A ≠ ⊥) : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have h0 : (maximalIdeal A).height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot]
    exact h
  have h1 : (1 : ℕ∞) ≤ (maximalIdeal A).height := Order.one_le_iff_ne_zero.mpr h0
  exact_mod_cast h1

private theorem czCentreMap_dim_le_one {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {x : A}
    (h : maximalIdeal A ∈ (Ideal.span {x}).minimalPrimes) : ringKrullDim A ≤ 1 := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) _ h
  exact_mod_cast this

private theorem czCentreMap_mk_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] (I : Ideal A)
    [IsLocalRing (A ⧸ I)] {x : A} (hx : x ∈ maximalIdeal A) :
    Ideal.Quotient.mk I x ∈ maximalIdeal (A ⧸ I) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hw
  have h1 : x * z ∈ maximalIdeal A := Ideal.mul_mem_right _ _ hx
  have h2 : x * z - 1 ∈ maximalIdeal A := by
    by_cases hI : I = ⊤
    · exact absurd (hI ▸ Ideal.Quotient.subsingleton_iff.mpr rfl) (not_subsingleton _)
    · exact le_maximalIdeal hI hw
  have : (1 : A) ∈ maximalIdeal A := by
    have := Ideal.sub_mem _ h1 h2
    rwa [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr this)

end CentreMap

section CentreMapPrime

variable {O D : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing D]
  [IsLocalRing D] [IsNoetherianRing D]

private theorem czCentreMap_maximalIdeal_ne_bot (y : Ideal O) [y.IsPrime] (hy : y ≠ maximalIdeal O)
    [IsLocalRing (O ⧸ y)] : maximalIdeal (O ⧸ y) ≠ ⊥ := by
  intro h
  apply hy
  apply le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top')
  intro x hx
  have := czCentreMap_mk_mem_maximalIdeal y hx
  rwa [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this

private theorem czCentreMap_mem_maximalIdeal_of_mk {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (f : A →+* B) {x : A} (hx : f x ∈ maximalIdeal B) : x ∈ maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact ((IsLocalRing.mem_maximalIdeal _).mp hx) (hu.map f)

private theorem czCentreMap_exists_prime (ι : O →+* D) (hm : (maximalIdeal O).map ι = maximalIdeal D)
    (hcoh : ∀ q : Ideal D, q.IsPrime → q ≠ maximalIdeal D → ∃ y' : Ideal D, y'.IsPrime ∧ q ≤ y' ∧
      y' ≠ maximalIdeal D ∧ ringKrullDim (D ⧸ y') = 1)
    (hquot : ∀ y : Ideal O, y.IsPrime → ringKrullDim (D ⧸ y.map ι) = ringKrullDim (O ⧸ y))
    (P : Ideal O) [P.IsPrime] (hP : P ≠ maximalIdeal O) (y'' : Ideal D) [y''.IsPrime]
    (hcomap : y''.comap ι = P) (hdim : ringKrullDim (D ⧸ y'') = ringKrullDim (O ⧸ P)) :
    ∃ y' : Ideal D, y'.IsPrime ∧ y'' ≤ y' ∧ y' ∈ ((y'.comap ι).map ι).minimalPrimes ∧
      ringKrullDim (O ⧸ y'.comap ι) = 1 ∧ y'.comap ι ≠ maximalIdeal O := by
  classical
  have : IsLocalRing (O ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (D ⧸ y'') := .of_surjective' _ Ideal.Quotient.mk_surjective

  obtain ⟨s, hs, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (O ⧸ P))
  have hsm : ∀ z ∈ s, z ∈ maximalIdeal (O ⧸ P) := fun z hz => hs.1.2 (Ideal.subset_span hz)
  have hmne : maximalIdeal (O ⧸ P) ≠ ⊥ := czCentreMap_maximalIdeal_ne_bot P hP
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hmne
    simp only [Finset.coe_empty, Ideal.span_empty] at hs
    have h : maximalIdeal (O ⧸ P) ∈ minimalPrimes (O ⧸ P) := hs
    rw [IsDomain.minimalPrimes_eq_singleton_bot] at h
    exact h
  obtain ⟨x0, hx0⟩ := hsne
  choose lift hlift using fun z : O ⧸ P => Ideal.Quotient.mk_surjective z
  have hliftm : ∀ z ∈ maximalIdeal (O ⧸ P), lift z ∈ maximalIdeal O := fun z hz =>
    czCentreMap_mem_maximalIdeal_of_mk (Ideal.Quotient.mk P) (by rwa [hlift])
  have hιm : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal D := fun x hx =>
    hm ▸ Ideal.mem_map_of_mem ι hx

  set T : Finset (D ⧸ y'') := (s.erase x0).image (fun z => Ideal.Quotient.mk y'' (ι (lift z)))
    with hT
  have hTm : (↑T : Set (D ⧸ y'')) ⊆ maximalIdeal (D ⧸ y'') := by
    intro w hw
    rw [hT, Finset.coe_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact czCentreMap_mk_mem_maximalIdeal y''
      (hιm _ (hliftm z (hsm z (Finset.mem_of_mem_erase hz))))
  have hTcard : T.card + 1 ≤ s.card := by
    have h1 : T.card ≤ (s.erase x0).card := Finset.card_image_le
    have h2 : (s.erase x0).card + 1 = s.card := Finset.card_erase_add_one hx0
    omega

  have hkrull := Ideal.height_le_ringKrullDim_quotient_add_encard
    (p := maximalIdeal (D ⧸ y'')) (↑T : Set (D ⧸ y'')) hTm
  rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard,
    Set.encard_coe_eq_coe_finsetCard] at hkrull
  have hpos : ¬ ringKrullDim ((D ⧸ y'') ⧸ Ideal.span (↑T : Set (D ⧸ y''))) ≤ 0 := by
    intro h0
    have h1 : ((s.card : ℕ∞) : WithBot ℕ∞) ≤ ((T.card : ℕ∞) : WithBot ℕ∞) :=
      calc _ ≤ _ := hkrull
        _ ≤ 0 + ((T.card : ℕ∞) : WithBot ℕ∞) := add_le_add h0 le_rfl
        _ = _ := zero_add _
    have h2 : (s.card : ℕ∞) ≤ T.card := WithBot.coe_le_coe.mp h1
    have h3 : s.card ≤ T.card := by exact_mod_cast h2
    omega
  have hspan : Ideal.span (↑T : Set (D ⧸ y'')) ≠ ⊤ := by
    intro htop
    have : Ideal.span (↑T : Set (D ⧸ y'')) ≤ maximalIdeal (D ⧸ y'') := Ideal.span_le.mpr hTm
    exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ this))
  have : Nontrivial ((D ⧸ y'') ⧸ Ideal.span (↑T : Set (D ⧸ y''))) :=
    Ideal.Quotient.nontrivial_iff.mpr hspan
  have : IsLocalRing ((D ⧸ y'') ⧸ Ideal.span (↑T : Set (D ⧸ y''))) :=
    .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨qb, hqb, hqbm⟩ : ∃ qb : Ideal ((D ⧸ y'') ⧸ Ideal.span (↑T : Set (D ⧸ y''))),
      qb.IsPrime ∧ ¬ qb.IsMaximal := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    apply hpos
    have : Ring.KrullDimLE 0 ((D ⧸ y'') ⧸ Ideal.span (↑T : Set (D ⧸ y''))) :=
      Ring.krullDimLE_zero_iff.mpr hall
    have h := (this : Order.KrullDimLE 0 (PrimeSpectrum _)).krullDim_le
    exact_mod_cast h
  set π : D →+* (D ⧸ y'') ⧸ Ideal.span (↑T : Set (D ⧸ y'')) :=
    (Ideal.Quotient.mk (Ideal.span (↑T : Set (D ⧸ y'')))).comp (Ideal.Quotient.mk y'') with hπ
  have hπs : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have : (qb.comap π).IsPrime := Ideal.comap_isPrime π qb
  have hy''q : y'' ≤ qb.comap π := by
    intro x hx
    rw [Ideal.mem_comap, hπ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    exact qb.zero_mem
  have hTq : ∀ z ∈ s.erase x0, ι (lift z) ∈ qb.comap π := by
    intro z hz
    rw [Ideal.mem_comap, hπ, RingHom.comp_apply]
    have : Ideal.Quotient.mk y'' (ι (lift z)) ∈ Ideal.span (↑T : Set (D ⧸ y'')) :=
      Ideal.subset_span (by rw [hT, Finset.coe_image]; exact ⟨z, hz, rfl⟩)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]
    exact qb.zero_mem
  have hqm : qb.comap π ≠ maximalIdeal D := by
    intro hqeq
    apply hqbm
    have : qb = maximalIdeal _ := by
      apply le_antisymm (le_maximalIdeal hqb.ne_top)
      intro w hw
      obtain ⟨x, rfl⟩ := hπs w
      have hx : x ∈ maximalIdeal D := czCentreMap_mem_maximalIdeal_of_mk π hw
      rw [← hqeq] at hx
      exact hx
    rw [this]
    exact maximalIdeal.isMaximal _
  obtain ⟨y', hy'p, hqy', hy'm, hy'dim⟩ := hcoh _ inferInstance hqm
  have := hy'p

  have hPy₁ : P ≤ y'.comap ι := hcomap ▸ Ideal.comap_mono (hy''q.trans hqy')
  have hty₁ : ∀ z ∈ s.erase x0, lift z ∈ y'.comap ι := fun z hz => hqy' (hTq z hz)
  have hy₁m : y'.comap ι ≠ maximalIdeal O := by
    intro h
    apply hy'm
    apply le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top')
    rw [← hm, ← h]
    exact Ideal.map_comap_le
  have : IsLocalRing (O ⧸ y'.comap ι) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hx0y : lift x0 ∈ maximalIdeal O := hliftm x0 (hsm x0 hx0)

  have hmin : maximalIdeal (O ⧸ y'.comap ι) ∈
      (Ideal.span {Ideal.Quotient.mk (y'.comap ι) (lift x0)}).minimalPrimes := by
    refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr
      (czCentreMap_mk_mem_maximalIdeal _ hx0y)⟩, fun J ⟨hJp, hJle⟩ _ => ?_⟩
    have := hJp
    set q0 := J.comap (Ideal.Quotient.mk (y'.comap ι)) with hq0
    have hy₁q0 : y'.comap ι ≤ q0 := by
      intro x hx
      rw [hq0, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact J.zero_mem
    have hPq0 : P ≤ q0 := hPy₁.trans hy₁q0
    have hx0q0 : lift x0 ∈ q0 := hJle (Ideal.mem_span_singleton_self _)
    have hsq0 : ∀ z ∈ s, lift z ∈ q0 := by
      intro z hz
      by_cases hzx : z = x0
      · rw [hzx]; exact hx0q0
      · exact hy₁q0 (hty₁ z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
    have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ q0 := by rw [Ideal.mk_ker]; exact hPq0
    have hJ0 : (q0.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hspanJ0 : Ideal.span (↑s : Set (O ⧸ P)) ≤ q0.map (Ideal.Quotient.mk P) := by
      rw [Ideal.span_le]
      intro z hz
      rw [← hlift z]
      exact Ideal.mem_map_of_mem _ (hsq0 z hz)
    have hmJ0 : maximalIdeal (O ⧸ P) ≤ q0.map (Ideal.Quotient.mk P) :=
      hs.2 ⟨hJ0, hspanJ0⟩ (le_maximalIdeal hJ0.ne_top)
    have hmq0 : maximalIdeal O ≤ q0 := by
      intro x hx
      have h1 : Ideal.Quotient.mk P x ∈ q0.map (Ideal.Quotient.mk P) :=
        hmJ0 (czCentreMap_mk_mem_maximalIdeal P hx)
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, rfl⟩
      refine q0.add_mem ha (hPq0 ?_)
      rwa [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hb
    intro w hw
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact hmq0 (czCentreMap_mem_maximalIdeal_of_mk _ hw)
  have hdim₁ : ringKrullDim (O ⧸ y'.comap ι) = 1 :=
    le_antisymm (czCentreMap_dim_le_one hmin)
      (czCentreMap_one_le_dim (czCentreMap_maximalIdeal_ne_bot _ hy₁m))
  refine ⟨y', hy'p, hy''q.trans hqy', ⟨⟨hy'p, Ideal.map_comap_le⟩, fun J ⟨hJp, hJle⟩ hJy' => ?_⟩,
    hdim₁, hy₁m⟩

  have := hJp
  by_contra hnot
  obtain ⟨r, hry', hrJ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hJy' (fun h => hnot (h ▸ le_rfl)))
  have hr0 : Ideal.Quotient.mk J r ∈ nonZeroDivisors (D ⧸ J) :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hrJ (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr0
  have hle : Ideal.span {Ideal.Quotient.mk J r} ≤ y'.map (Ideal.Quotient.mk J) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hry')
  have h2 : ringKrullDim ((D ⧸ J) ⧸ y'.map (Ideal.Quotient.mk J)) ≤
      ringKrullDim ((D ⧸ J) ⧸ Ideal.span {Ideal.Quotient.mk J r}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  have h3 : ringKrullDim ((D ⧸ J) ⧸ y'.map (Ideal.Quotient.mk J)) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJy'), hy'dim]
  have h4 : ringKrullDim (D ⧸ J) ≤ 1 := by
    rw [← hdim₁, ← hquot _ inferInstance]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hJle)
      (Ideal.Quotient.factor_surjective hJle)
  have h5 : (1 : WithBot ℕ∞) + 1 ≤ 1 := by
    calc (1 : WithBot ℕ∞) + 1 = ringKrullDim ((D ⧸ J) ⧸ y'.map (Ideal.Quotient.mk J)) + 1 := by
          rw [h3]
      _ ≤ ringKrullDim ((D ⧸ J) ⧸ Ideal.span {Ideal.Quotient.mk J r}) + 1 := add_le_add h2 le_rfl
      _ ≤ ringKrullDim (D ⧸ J) := h1
      _ ≤ 1 := h4
  exact absurd h5 (by decide)

end CentreMapPrime

section LocalizationCentre

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

private lemma czLocalizationCentre_charZero_residue {R : Type*} [CommRing R] [IsLocalRing R]
    (f : k →+* R) : CharZero (ResidueField R) :=
  charZero_of_injective_ringHom (f := (residue R).comp f) (RingHom.injective _)

private lemma czLocalizationCentre_dim_lt {R : Type*} [CommRing R]
    (h : ringKrullDim R ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim R < ((d + 2 : ℕ) : WithBot ℕ∞) :=
  lt_of_le_of_lt h (by exact_mod_cast (by omega : d + 1 < d + 2))

private theorem czLocalizationCentre_main (g : Gauge (d + 2)) (hg : GoodLarge g)
    (hO : Excellent.ExcLocal k d O)
    [(centre g O).IsPrime] [(ClassDD.pStar (Completion O) g).IsPrime]
    (hdesc : DescentAt g (Localization.AtPrime (centre g O))) :
    io g (Localization.AtPrime (centre g O)) = io g O ∧
      centre g (Localization.AtPrime (centre g O)) =
        maximalIdeal (Localization.AtPrime (centre g O)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        (ideal g (Localization.AtPrime (centre g O)) a).map
            (Localization.localRingHom (centre g O) (ClassDD.pStar (Completion O) g)
              (algebraMap O (Completion O)) rfl) =
          (ClassDD.dIdeal (Completion O) g a).map
            (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))) := by
  classical
  have := hO.isDomain
  have : IsNoetherianRing (Completion O) := CharZero.completion_isNoetherianRing O
  have : CharZero (ResidueField (Completion O)) :=
    czLocalizationCentre_charZero_residue ((algebraMap O (Completion O)).comp (algebraMap k O))
  have hD : IsClassDD (Completion O) := CharZero.isClassDD_completion hO
  have hdimD : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [CharZero.completion_ringKrullDim O]
    exact czLocalizationCentre_dim_lt hO.dim_le
  have hO₁ : Excellent.ExcLocal k d (Localization.AtPrime (centre g O)) :=
    Excellent.Descent.eftLocal_localization hO (centre g O)
  have : CharZero (ResidueField (Completion (Localization.AtPrime (centre g O)))) :=
    czLocalizationCentre_charZero_residue ((algebraMap (Localization.AtPrime (centre g O))
      (Completion (Localization.AtPrime (centre g O)))).comp
        (algebraMap k (Localization.AtPrime (centre g O))))
  have hD₁ : IsClassDD (Completion (Localization.AtPrime (centre g O))) :=
    CharZero.isClassDD_completion hO₁
  have hdim₁ : ringKrullDim (Completion (Localization.AtPrime (centre g O))) <
      ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [CharZero.completion_ringKrullDim (Localization.AtPrime (centre g O))]
    exact czLocalizationCentre_dim_lt hO₁.dim_le
  set Q := ClassDD.pStar (Completion O) g with hQ
  have : CharZero (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
      (Localization.AtPrime Q))) :=
    czLocalizationCentre_charZero_residue ((algebraMap (Localization.AtPrime Q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))).comp
        ((algebraMap (Completion O) (Localization.AtPrime Q)).comp
          ((algebraMap O (Completion O)).comp (algebraMap k O))))
  have hι₂ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime Q)
  obtain ⟨hD₂, hio₂, hd₂, hP₂⟩ := CharZero.ClassDD.sc1_pStar hD g hg hdimD Q rfl hι₂
  have hdim₂ : ringKrullDim (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
      (Localization.AtPrime Q)) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [CharZero.completion_ringKrullDim (Localization.AtPrime Q)]
    refine lt_of_le_of_lt ?_ hdimD
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
    exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  set ρ := Localization.localRingHom (centre g O) Q (algebraMap O (Completion O)) rfl with hρ
  have : IsLocalHom ρ := by
    rw [hρ]; exact Localization.isLocalHom_localRingHom _ _ _ rfl
  obtain ⟨hflatE, hS⟩ := excFormalFibreCharZero_fs k hO.excellent (centre g O) Q rfl
  have hι₁ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime (centre g O))
  have hflat₂ : (algebraMap (Localization.AtPrime Q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hflat : ((algebraMap (Localization.AtPrime Q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))).comp ρ).Flat :=
    hflatE
  have : IsNoetherianRing (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
      (Localization.AtPrime Q)) := CharZero.completion_isNoetherianRing (Localization.AtPrime Q)
  have : IsLocalHom (Excellent.excFormalFibreMap (centre g O) Q rfl) := RingHom.isLocalHom_comp _ _
  have hιid : LocalInvariant.IsLocalCompletion (RingHom.id (AdicCompletion
      (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) :=
    ⟨hι₂.isAdicComplete, fun n => Ideal.comap_id _, fun n x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨a, rfl⟩⟩
  have hflatid : ((RingHom.id (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
      (Localization.AtPrime Q))).comp (Excellent.excFormalFibreMap (centre g O) Q rfl)).Flat := by
    rw [RingHom.id_comp]
    exact hflatE
  have hθ : (czLocalizationCentre_map ρ).comp (algebraMap (Localization.AtPrime (centre g O))
      (Completion (Localization.AtPrime (centre g O)))) =
      (RingHom.id (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q))).comp (Excellent.excFormalFibreMap (centre g O) Q rfl) := by
    rw [RingHom.id_comp]
    exact czLocalizationCentre_map_comp ρ
  obtain ⟨hio, hd, hPst⟩ := CharZero.ClassDD.io_eq_of_fs hD₁ hD₂ g hg hdim₁ hdim₂
    (Excellent.excFormalFibreMap (centre g O) Q rfl) hι₁ hιid hflatid hθ hS
  refine ⟨?_, ?_, ?_⟩
  · show ClassDD.io _ g = ClassDD.io _ g
    rw [← hio, hio₂]
  · have := hdesc.centre_isPrime
    apply le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top')
    have hc := hdesc.map_centre
    have h1 : (centre g (Localization.AtPrime (centre g O))).map
        ((algebraMap (Localization.AtPrime Q) (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
          (Localization.AtPrime Q))).comp ρ) = maximalIdeal _ := by
      rw [← hP₂, hPst, ← hc, Ideal.map_map, czLocalizationCentre_map_comp]
    rw [← czLocalizationCentre_comap_map _ hflat (centre g (Localization.AtPrime (centre g O))), h1]
    exact le_of_eq (IsLocalRing.maximalIdeal_comap _).symm
  · intro a ha ha1
    have h1 := hdesc.map_ideal a ha ha1
    have h2 : ((ideal g (Localization.AtPrime (centre g O)) a).map ρ).map
        (algebraMap (Localization.AtPrime Q) (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
          (Localization.AtPrime Q))) =
        ((ClassDD.dIdeal (Completion O) g a).map (algebraMap (Completion O)
          (Localization.AtPrime Q))).map (algebraMap (Localization.AtPrime Q)
            (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) := by
      rw [Ideal.map_map, Ideal.map_map, ← hd₂ a ha ha1, hd a ha ha1, ← h1, Ideal.map_map,
        czLocalizationCentre_map_comp]
    rw [← czLocalizationCentre_comap_map _ hflat₂ ((ideal g (Localization.AtPrime (centre g O)) a).map ρ),
      h2, czLocalizationCentre_comap_map _ hflat₂]

end LocalizationCentre

section MapIdealMain

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

private theorem czMapIdeal_main (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    [(centre g O).IsPrime] [(ClassDD.pStar (Completion O) g).IsPrime]
    (hPD : (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g)
    (hloc : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g (Localization.AtPrime (centre g O)) a).map
          (Localization.localRingHom (centre g O) (ClassDD.pStar (Completion O) g)
            (algebraMap O (Completion O)) rfl) =
        (ClassDD.dIdeal (Completion O) g a).map
          (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))))
    (hprim : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g (Localization.AtPrime (centre g O)) a).radical =
        maximalIdeal (Localization.AtPrime (centre g O))) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a ∧
      (ideal g O a).IsPrimary ∧ (ideal g O a).radical = centre g O := by
  classical
  have : IsNoetherianRing (Completion O) := CharZero.completion_isNoetherianRing O
  have : CharZero (ResidueField (Completion O)) :=
    czLocalizationCentre_charZero_residue ((algebraMap O (Completion O)).comp (algebraMap k O))
  have hD : IsClassDD (Completion O) := CharZero.isClassDD_completion hO
  have hdimD : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [CharZero.completion_ringKrullDim O]
    exact czLocalizationCentre_dim_lt hO.dim_le
  obtain ⟨hdprim, hdrad⟩ := CharZero.ClassDD.dIdeal_isPrimary hD g hg hdimD ha ha'
  have hbprim : (ideal g (Localization.AtPrime (centre g O)) a).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (hprim a ha ha' ▸ maximalIdeal.isMaximal _)
  have hIprim : ((ideal g (Localization.AtPrime (centre g O)) a).comap
      (algebraMap O (Localization.AtPrime (centre g O)))).IsPrimary := hbprim.comap _
  have hIrad : ((ideal g (Localization.AtPrime (centre g O)) a).comap
      (algebraMap O (Localization.AtPrime (centre g O)))).radical = centre g O := by
    rw [← Ideal.comap_radical, hprim a ha ha']
    exact Localization.AtPrime.under_maximalIdeal
  have hIb : ((ideal g (Localization.AtPrime (centre g O)) a).comap
      (algebraMap O (Localization.AtPrime (centre g O)))).map
        (algebraMap O (Localization.AtPrime (centre g O))) =
      ideal g (Localization.AtPrime (centre g O)) a :=
    IsLocalization.map_under (centre g O).primeCompl _ _
  have hcomm : (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))).comp
      (algebraMap O (Completion O)) =
      (Localization.localRingHom (centre g O) (ClassDD.pStar (Completion O) g)
        (algebraMap O (Completion O)) rfl).comp (algebraMap O (Localization.AtPrime (centre g O))) := by
    refine RingHom.ext fun x => ?_
    exact (Localization.localRingHom_to_map _ _ _ rfl x).symm
  have h4 : (((ideal g (Localization.AtPrime (centre g O)) a).comap
      (algebraMap O (Localization.AtPrime (centre g O)))).map (algebraMap O (Completion O))).map
        (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))) =
      (ClassDD.dIdeal (Completion O) g a).map
        (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))) := by
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, hIb]
    exact hloc a ha ha'
  have hsatI : ∀ x : Completion O,
      algebraMap _ (Localization.AtPrime (ClassDD.pStar (Completion O) g)) x ∈
        (((ideal g (Localization.AtPrime (centre g O)) a).comap
          (algebraMap O (Localization.AtPrime (centre g O)))).map (algebraMap O (Completion O))).map
            (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))) →
      x ∈ ((ideal g (Localization.AtPrime (centre g O)) a).comap
          (algebraMap O (Localization.AtPrime (centre g O)))).map (algebraMap O (Completion O)) := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (ClassDD.pStar (Completion O) g).primeCompl
        _ _ x).mp hx
    exact czMapIdeal_saturated (centre g O) (ClassDD.pStar (Completion O) g) hPD _ hIprim hIrad x m
      hm hmx
  have hsatD : ∀ x : Completion O,
      algebraMap _ (Localization.AtPrime (ClassDD.pStar (Completion O) g)) x ∈
        (ClassDD.dIdeal (Completion O) g a).map
          (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))) →
      x ∈ ClassDD.dIdeal (Completion O) g a := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (ClassDD.pStar (Completion O) g).primeCompl
        _ _ x).mp hx
    rcases (Ideal.isPrimary_iff.mp hdprim).2 (by rwa [mul_comm] at hmx) with h | h
    · exact h
    · exact absurd (hdrad ▸ h) hm
  have hmapeq : ((ideal g (Localization.AtPrime (centre g O)) a).comap
      (algebraMap O (Localization.AtPrime (centre g O)))).map (algebraMap O (Completion O)) =
      ClassDD.dIdeal (Completion O) g a := by
    apply le_antisymm
    · intro x hx
      exact hsatD x (h4 ▸ Ideal.mem_map_of_mem _ hx)
    · intro x hx
      exact hsatI x (h4.symm ▸ Ideal.mem_map_of_mem _ hx)
  have hideal : ideal g O a = (ideal g (Localization.AtPrime (centre g O)) a).comap
      (algebraMap O (Localization.AtPrime (centre g O))) := by
    show (ClassDD.dIdeal (Completion O) g a).comap (algebraMap O (Completion O)) = _
    rw [← hmapeq]
    exact czLocalizationCentre_comap_map _ (RingHom.flat_algebraMap_iff.mpr inferInstance) _
  rw [hideal]
  exact ⟨hmapeq, hIprim, hIrad⟩

end MapIdealMain

section CentreMapMain

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

private theorem czCentreMap_descentAt (g : Gauge (d + 2)) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → Excellent.Descent.DescentUpTo k d g m) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) (y : Ideal O) [y.IsPrime]
    (hy : y ≠ maximalIdeal O) : DescentAt g (Localization.AtPrime y) := by
  have hlt : ringKrullDim (Localization.AtPrime y) < (n : WithBot ℕ∞) :=
    lt_of_lt_of_le (ringKrullDim_localization_lt y hy) hdim
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have h1 : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime y) :=
        ringKrullDim_nonneg_of_nontrivial
      exact absurd hlt (not_lt.mpr (by simpa using h1))
    · exact h0
  exact hIH (n - 1) (by omega) _ (Excellent.Descent.eftLocal_localization hO y)
    (czCentreMap_le_pred hlt)

private theorem czCentreMap_ringKrullDim_quotient (y : Ideal O) [y.IsPrime] :
    ringKrullDim (Completion O ⧸ y.map (algebraMap O (Completion O))) = ringKrullDim (O ⧸ y) := by
  have : IsLocalRing (O ⧸ y) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk y) = maximalIdeal (O ⧸ y) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact czCentreMap_mk_mem_maximalIdeal y hx
    · intro w hw
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
      exact Ideal.mem_map_of_mem _ (czCentreMap_mem_maximalIdeal_of_mk _ hw)
  obtain ⟨e, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk y)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ y)) hK
  have h1 := ringKrullDim_eq_of_ringEquiv e
  rw [Ideal.mk_ker] at h1
  rw [h1, CharZero.completion_ringKrullDim (O ⧸ y)]

private theorem czCentreMap_main (g : Gauge (d + 2)) (hg : GoodLarge g) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → Excellent.Descent.DescentUpTo k d g m) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) [(centre g O).IsPrime]
    (hP : centre g O ≠ maximalIdeal O)
    (hio : io g (Localization.AtPrime (centre g O)) = io g O) :
    (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g := by
  classical
  have := hO.isDomain
  have : IsNoetherianRing (Completion O) := CharZero.completion_isNoetherianRing O
  have : CharZero (ResidueField (Completion O)) :=
    czLocalizationCentre_charZero_residue ((algebraMap O (Completion O)).comp (algebraMap k O))
  have hD : IsClassDD (Completion O) := CharZero.isClassDD_completion hO
  have hdimD : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [CharZero.completion_ringKrullDim O]
    exact czLocalizationCentre_dim_lt hO.dim_le
  have : (ClassDD.pStar (Completion O) g).IsPrime := CharZero.ClassDD.pStar_isPrime hD g hg hdimD
  have hle : (centre g O).map (algebraMap O (Completion O)) ≤ ClassDD.pStar (Completion O) g :=
    Ideal.map_comap_le
  refine le_antisymm hle ?_
  have hrad : ((centre g O).map (algebraMap O (Completion O))).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr
      (excFormalFibreCharZero_isReduced k hO.excellent _)
  rw [← hrad.radical, ← Ideal.sInf_minimalPrimes]
  refine le_sInf fun y'' hy'' => ?_
  have : y''.IsPrime := hy''.1.1
  have hcomap : y''.comap (algebraMap O (Completion O)) = centre g O :=
    CharZero.comap_eq_of_mem_minimalPrimes hO (centre g O) y'' hy''
  have hass : y'' ∈ associatedPrimes (Completion O)
      (Completion O ⧸ (centre g O).map (algebraMap O (Completion O))) := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rwa [Ideal.annihilator_quotient]
  have hdim'' :=
    (excFormalFibreCharZero_associatedPrimes k hO.excellent (centre g O) y'' hass).2.2
  obtain ⟨y', hy'p, hy''y', hy'min, hy₁dim, hy₁m⟩ :=
    czCentreMap_exists_prime (algebraMap O (Completion O)) AdicCompletion.maximalIdeal_eq_map.symm
      (fun q hq hqm => by have := hq; exact exists_le_ringKrullDim_quotient_eq_one q hqm)
      (fun y hy => by have := hy; exact czCentreMap_ringKrullDim_quotient y)
      (centre g O) hP y'' hcomap hdim''
  have := hy'p
  have hdesc₁ : DescentAt g (Localization.AtPrime (y'.comap (algebraMap O (Completion O)))) :=
    czCentreMap_descentAt g n hIH hO hdim _ hy₁m
  obtain ⟨hle₁, hiff₁, himp₁⟩ := CharZero.comparison_step g hg hO
    (y'.comap (algebraMap O (Completion O))) hy₁dim y' hy'min rfl hdesc₁
  have hPy₁ : centre g O ≤ y'.comap (algebraMap O (Completion O)) :=
    hcomap ▸ Ideal.comap_mono hy''y'
  obtain ⟨hle₂, hiff₂⟩ := io_atPrime_le_of_le g (centre g O) _ hPy₁ hdesc₁
  have heq₁ : io g (Localization.AtPrime (y'.comap (algebraMap O (Completion O)))) = io g O :=
    le_antisymm (hio ▸ hle₂) hle₁
  have hQy' := hiff₁.mp heq₁
  have hcen := hiff₂.mp (by rw [hio, heq₁])
  obtain ⟨-, hmapc⟩ := himp₁ hQy'
  have hcomm : (Localization.localRingHom (y'.comap (algebraMap O (Completion O))) y'
      (algebraMap O (Completion O)) rfl).comp
        (algebraMap O (Localization.AtPrime (y'.comap (algebraMap O (Completion O))))) =
      (algebraMap (Completion O) (Localization.AtPrime y')).comp (algebraMap O (Completion O)) := by
    refine RingHom.ext fun x => ?_
    exact Localization.localRingHom_to_map _ _ _ rfl x
  intro z hz
  have h1 : algebraMap (Completion O) (Localization.AtPrime y') z ∈
      (ClassDD.pStar (Completion O) g).map (algebraMap (Completion O) (Localization.AtPrime y')) :=
    Ideal.mem_map_of_mem _ hz
  rw [← hmapc] at h1
  have h2 : (centre g (Localization.AtPrime (y'.comap (algebraMap O (Completion O))))).map
      (Localization.localRingHom (y'.comap (algebraMap O (Completion O))) y'
        (algebraMap O (Completion O)) rfl) ≤
      y''.map (algebraMap (Completion O) (Localization.AtPrime y')) := by
    refine (Ideal.map_mono hcen).trans ?_
    rw [Ideal.map_map, hcomm, ← Ideal.map_map]
    exact Ideal.map_mono hy''.1.2
  have h3 : z ∈ (y''.map (algebraMap (Completion O) (Localization.AtPrime y'))).comap
      (algebraMap (Completion O) (Localization.AtPrime y')) := h2 h1
  have hdisj : Disjoint (y'.primeCompl : Set (Completion O)) y'' :=
    Set.disjoint_left.mpr fun x hx hx'' => hx (hy''y' hx'')
  rwa [show (y''.map (algebraMap (Completion O) (Localization.AtPrime y'))).comap
      (algebraMap (Completion O) (Localization.AtPrime y')) = y'' from
    IsLocalization.under_map_of_isPrime_disjoint y'.primeCompl _ inferInstance hdisj] at h3

end CentreMapMain

section Assembly

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

private theorem czAssembly_main (g : Gauge (d + 2)) (hg : GoodLarge g) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → Excellent.Descent.DescentUpTo k d g m) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) : DescentAt g O := by
  by_cases hPm : centre g O = maximalIdeal O
  · exact CharZero.lowerDimension_descentAt_of_centre_eq_maximalIdeal g hg n hIH hO hdim hPm
  have : IsNoetherianRing (Completion O) := CharZero.completion_isNoetherianRing O
  have : CharZero (ResidueField (Completion O)) :=
    czLocalizationCentre_charZero_residue ((algebraMap O (Completion O)).comp (algebraMap k O))
  have hD : IsClassDD (Completion O) := CharZero.isClassDD_completion hO
  have hdimD : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [CharZero.completion_ringKrullDim O]
    exact czLocalizationCentre_dim_lt hO.dim_le
  have hPprime : (centre g O).IsPrime := CharZero.centre_isPrime g hg hO
  have hQprime : (ClassDD.pStar (Completion O) g).IsPrime :=
    CharZero.ClassDD.pStar_isPrime hD g hg hdimD
  have hdescP : DescentAt g (Localization.AtPrime (centre g O)) :=
    czCentreMap_descentAt g n hIH hO hdim _ hPm
  obtain ⟨hio, hcen, hloc⟩ := czLocalizationCentre_main g hg hO hdescP
  have hPD := czCentreMap_main g hg n hIH hO hdim hPm hio
  have hprim : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g (Localization.AtPrime (centre g O)) a).radical =
        maximalIdeal (Localization.AtPrime (centre g O)) :=
    fun a ha ha' => (hdescP.radical_ideal a ha ha').trans hcen
  have hmi := fun a ha ha' => czMapIdeal_main g hg hO hPD hloc hprim a ha ha'
  have hD' : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a :=
    fun a ha ha' => (hmi a ha ha').1
  exact ⟨hPprime, hPD, hD', fun a ha ha' => (hmi a ha ha').2.1, fun a ha ha' => (hmi a ha ha').2.2,
    fun y _ => CharZero.lowerDimension_io_le g hg n hIH hO hdim y,
    fun y _ => (CharZero.lowerDimension_io_eq_iff g hg n hIH hO hdim hio hPD hD' y).1,
    fun y _ hy => ((CharZero.lowerDimension_io_eq_iff g hg n hIH hO hdim hio hPD hD' y).2 hy).1,
    fun y _ hy => ((CharZero.lowerDimension_io_eq_iff g hg n hIH hO hdim hio hPD hD' y).2 hy).2⟩

end Assembly

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem centreExtension_descentAt_of_lower (g : Gauge (d + 2)) (hg : GoodLarge g) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → Excellent.Descent.DescentUpTo k d g m) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) : DescentAt g O := by
  exact czAssembly_main g hg n hIH hO hdim

theorem centreExtension_localization_centre (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    [(centre g O).IsPrime] [(ClassDD.pStar (Completion O) g).IsPrime]
    (_hP : centre g O ≠ maximalIdeal O)
    (hdesc : DescentAt g (Localization.AtPrime (centre g O))) :
    io g (Localization.AtPrime (centre g O)) = io g O ∧
      centre g (Localization.AtPrime (centre g O)) =
        maximalIdeal (Localization.AtPrime (centre g O)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        (ideal g (Localization.AtPrime (centre g O)) a).map
            (Localization.localRingHom (centre g O) (ClassDD.pStar (Completion O) g)
              (algebraMap O (Completion O)) rfl) =
          (ClassDD.dIdeal (Completion O) g a).map
            (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))) := by
  exact czLocalizationCentre_main g hg hO hdesc

theorem centreExtension_map_centre_of_lower (g : Gauge (d + 2)) (hg : GoodLarge g) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → Excellent.Descent.DescentUpTo k d g m) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) [(centre g O).IsPrime]
    (hP : centre g O ≠ maximalIdeal O)
    (hio : io g (Localization.AtPrime (centre g O)) = io g O) :
    (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g := by
  exact czCentreMap_main g hg n hIH hO hdim hP hio

theorem centreExtension_map_ideal_of_map_centre (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    [(centre g O).IsPrime] [(ClassDD.pStar (Completion O) g).IsPrime]
    (hPD : (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g)
    (hloc : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g (Localization.AtPrime (centre g O)) a).map
          (Localization.localRingHom (centre g O) (ClassDD.pStar (Completion O) g)
            (algebraMap O (Completion O)) rfl) =
        (ClassDD.dIdeal (Completion O) g a).map
          (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))))
    (hprim : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g (Localization.AtPrime (centre g O)) a).radical =
        maximalIdeal (Localization.AtPrime (centre g O))) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a ∧
      (ideal g O a).IsPrimary ∧ (ideal g O a).radical = centre g O := by
  exact czMapIdeal_main g hg hO hPD hloc hprim a ha ha'

end LargeCharacteristic.CharZero

end
