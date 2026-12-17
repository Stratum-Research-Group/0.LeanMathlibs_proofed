import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.RegularLocalRingQuotientByNonSquare
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace FaithfullyFlatRegularParameters

theorem isPartOfRegularSystemOfParameters_iff {A : Type*} [CommRing A] [IsLocalRing A] {s : ℕ} (x : Fin s → A) :
    IsPartOfRegularSystemOfParameters x ↔ (∀ l, x l ∈ maximalIdeal A) ∧
      ∀ c : Fin s → A, ∑ l, c l * x l ∈ maximalIdeal A ^ 2 → ∀ l, c l ∈ maximalIdeal A := by
  have cot : ∀ (h : ∀ l, x l ∈ maximalIdeal A) (c : Fin s → A),
      ∑ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
        (maximalIdeal A).toCotangent ⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ := by
    intro h c
    have e1 : ∀ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
        (maximalIdeal A).toCotangent (c l • ⟨x l, h l⟩) := fun l => by
      rw [map_smul]; exact algebraMap_smul (ResidueField A) (c l) _
    simp only [e1, ← map_sum]
    congr 1
    ext
    simp [smul_eq_mul]
  constructor
  · rintro ⟨h, hli⟩
    refine ⟨h, fun c hc l => ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun l => residue A (c l)) (by rw [cot h c, Ideal.toCotangent_eq_zero]; exact hc) l
    exact (residue_eq_zero_iff _).1 this
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hcg using fun l => residue_surjective (R := A) (g l)
    have hg' : g = fun l => residue A (c l) := funext fun l => (hcg l).symm
    subst hg'
    rw [cot h c, Ideal.toCotangent_eq_zero] at hg
    exact (residue_eq_zero_iff _).2 (hc c hg l)

theorem isPartOfRegularSystemOfParameters_mul_isUnit {A : Type*} [CommRing A] [IsLocalRing A] {s : ℕ} (x w : Fin s → A) (hw : ∀ l, IsUnit (w l))
    (hx : IsPartOfRegularSystemOfParameters x) : IsPartOfRegularSystemOfParameters (fun l => x l * w l) := by
  rw [isPartOfRegularSystemOfParameters_iff] at hx ⊢
  refine ⟨fun l => Ideal.mul_mem_right _ _ (hx.1 l), fun c hc l => ?_⟩
  have e : ∑ l, (c l * w l) * x l = ∑ l, c l * (x l * w l) := Finset.sum_congr rfl fun l _ => by ring
  have h1 := hx.2 (fun l => c l * w l) (by rw [e]; exact hc) l
  obtain ⟨u, hu⟩ := hw l
  have : c l = (c l * w l) * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [this]; exact Ideal.mul_mem_right _ _ h1

theorem prime_of_isPartOfRegularSystemOfParameters {A : Type u} [CommRing A] [IsRegularLocalRing A] {s : ℕ} (x : Fin s → A) (hx : IsPartOfRegularSystemOfParameters x)
    (l : Fin s) : Prime (x l) := by
  rw [isPartOfRegularSystemOfParameters_iff] at hx
  have hm := hx.1 l
  have hsq : x l ∉ maximalIdeal A ^ 2 := fun h => by
    have e : ∑ i, (Pi.single l (1 : A) : Fin s → A) i * x i = x l := by
      rw [Finset.sum_eq_single l (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp
    have := hx.2 (Pi.single l 1) (by rw [e]; exact h) l
    simp only [Pi.single_eq_same] at this
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hreg := Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient.isRegularLocalRing_quotient_of_not_mem_sq hm hsq
  obtain ⟨hdom, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (A ⧸ Ideal.span {x l})
  have hne : x l ≠ 0 := fun h => hsq (by rw [h]; exact zero_mem _)
  exact (Ideal.span_singleton_prime hne).1 ((Ideal.Quotient.isDomain_iff_prime _).1 hdom)

theorem span_singleton_mem_minimalPrimes_of_dvd {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] {q π₀ : A}
    (hq : Prime q) (hd : q ∣ π₀) (h0 : π₀ ≠ 0) : Ideal.span {q} ∈ (Ideal.span {π₀}).minimalPrimes := by
  have hP : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have hle : Ideal.span {π₀} ≤ Ideal.span {q} := Ideal.span_singleton_le_span_singleton.2 hd
  refine ⟨⟨hP, hle⟩, ?_⟩
  intro P hPPrime hPq
  obtain ⟨hPp, hPle⟩ := hPPrime
  have hne : P ≠ ⊥ := fun h => h0 (by
    rw [h] at hPle; exact Ideal.span_singleton_eq_bot.1 (le_bot_iff.1 hPle))
  obtain ⟨x, hxP, hx⟩ := hPp.exists_mem_prime_of_ne_bot hne
  have hqx : q ∣ x := Ideal.mem_span_singleton.1 (hPq hxP)
  obtain ⟨u, hu⟩ := hq.associated_of_dvd hx hqx
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  have : q = x * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [this]; exact P.mul_mem_right _ hxP

section

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
  [IsLocalHom (algebraMap O O')]

theorem algebraMap_mem_maximalIdeal_iff (a : O) : algebraMap O O' a ∈ maximalIdeal O' ↔ a ∈ maximalIdeal O := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

theorem map_maximalIdeal_sq_le_maximalIdeal_sq : (maximalIdeal O ^ 2).map (algebraMap O O') ≤ maximalIdeal O' ^ 2 := by
  have h : (maximalIdeal O).map (algebraMap O O') ≤ maximalIdeal O' :=
    Ideal.map_le_iff_le_comap.2 fun a ha => (algebraMap_mem_maximalIdeal_iff a).2 ha
  rw [pow_two, pow_two, Ideal.map_mul]; exact Ideal.mul_mono h h

theorem isPartOfRegularSystemOfParameters_of_map {s : ℕ} (x : Fin s → O) (hx : ∀ l, x l ∈ maximalIdeal O)
    (h : IsPartOfRegularSystemOfParameters (fun l => algebraMap O O' (x l))) : IsPartOfRegularSystemOfParameters x := by
  rw [isPartOfRegularSystemOfParameters_iff] at h ⊢
  refine ⟨hx, fun c hc l => ?_⟩
  have h2 : ∑ l, algebraMap O O' (c l) * algebraMap O O' (x l) ∈ maximalIdeal O' ^ 2 := by
    have := map_maximalIdeal_sq_le_maximalIdeal_sq (O' := O') (Ideal.mem_map_of_mem (algebraMap O O') hc)
    simpa only [map_sum, map_mul] using this
  exact (algebraMap_mem_maximalIdeal_iff _).1 (h.2 _ h2 l)

theorem isPartOfRegularSystemOfParameters_map_of_faithfullyFlat [Module.FaithfullyFlat O O'] (hm : (maximalIdeal O).map (algebraMap O O') = maximalIdeal O')
    (hres : Function.Surjective (ResidueField.map (algebraMap O O'))) {s : ℕ} (y : Fin s → O) (hy : IsPartOfRegularSystemOfParameters y) :
    IsPartOfRegularSystemOfParameters (fun l => algebraMap O O' (y l)) := by
  rw [isPartOfRegularSystemOfParameters_iff] at hy ⊢
  refine ⟨fun l => (algebraMap_mem_maximalIdeal_iff _).2 (hy.1 l), fun c hc l => ?_⟩
  have hlift : ∀ l, ∃ a : O, c l - algebraMap O O' a ∈ maximalIdeal O' := by
    intro l
    obtain ⟨r, hr⟩ := hres (residue O' (c l))
    obtain ⟨a, rfl⟩ := residue_surjective r
    refine ⟨a, ?_⟩
    rw [ResidueField.map_residue] at hr
    rw [← residue_eq_zero_iff, map_sub, ← hr, sub_self]
  choose a ha using hlift
  have hsum : algebraMap O O' (∑ l, a l * y l) ∈ maximalIdeal O' ^ 2 := by
    have e : algebraMap O O' (∑ l, a l * y l) = ∑ l, c l * algebraMap O O' (y l) -
        ∑ l, (c l - algebraMap O O' (a l)) * algebraMap O O' (y l) := by
      rw [← Finset.sum_sub_distrib, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
    rw [e]
    refine Ideal.sub_mem _ hc (Ideal.sum_mem _ fun l _ => ?_)
    rw [pow_two]; exact Ideal.mul_mem_mul (ha l) ((algebraMap_mem_maximalIdeal_iff _).2 (hy.1 l))
  have hsq : maximalIdeal O' ^ 2 = (maximalIdeal O ^ 2).map (algebraMap O O') := by rw [Ideal.map_pow, hm]
  rw [hsq] at hsum
  have hmem : ∑ l, a l * y l ∈ maximalIdeal O ^ 2 := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (maximalIdeal O ^ 2)]; exact hsum
  have hal := hy.2 a hmem l
  have : c l = (c l - algebraMap O O' (a l)) + algebraMap O O' (a l) := by ring
  rw [this]; exact Ideal.add_mem _ (ha l) ((algebraMap_mem_maximalIdeal_iff _).2 hal)

end

section

variable {O O' : Type*} [CommRing O] [CommRing O'] [Algebra O O']

theorem algebraMap_dvd_of_mul_eq_mul_of_not_dvd [Module.Flat O O'] {q r : O} (hq : Prime q) (hr : ¬ q ∣ r) {y z : O'}
    (h : algebraMap O O' r * y = algebraMap O O' q * z) : algebraMap O O' q ∣ y := by
  have hrel : ∑ i : Fin 2, (![r, -q] : Fin 2 → O) i • (![y, z] : Fin 2 → O') i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, map_neg, neg_mul, h]
    exact add_neg_cancel _
  obtain ⟨k, a, yv, hx, hsum⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := O) (M := O')
    (f := (![r, -q] : Fin 2 → O)) (x := (![y, z] : Fin 2 → O')) hrel
  have hdiv : ∀ j, q ∣ a 0 j := by
    intro j
    have h1 := hsum j
    rw [Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 : q ∣ r * a 0 j := ⟨a 1 j, by linear_combination h1⟩
    exact (hq.dvd_or_dvd h2).resolve_left hr
  have hy : y = ∑ j, a 0 j • yv j := by simpa using hx 0
  rw [hy]
  refine Finset.dvd_sum fun j _ => ?_
  obtain ⟨b, hb⟩ := hdiv j
  rw [Algebra.smul_def, hb, map_mul, mul_assoc]
  exact dvd_mul_right _ _

theorem comap_span_singleton_eq_of_dvd [Module.Flat O O'] [IsDomain O'] {q : O} (hq : Prime q) (hq0 : algebraMap O O' q ≠ 0) {x3 : O'}
    (hx3 : ¬ IsUnit x3) (hd : x3 ∣ algebraMap O O' q) :
    (Ideal.span {x3}).comap (algebraMap O O') = Ideal.span {q} := by
  apply le_antisymm
  · intro r hr
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hr
    rw [Ideal.mem_span_singleton]
    by_contra hqr
    obtain ⟨y3, hy3⟩ := hd
    obtain ⟨r3, hr3⟩ := hr
    have h : algebraMap O O' r * y3 = algebraMap O O' q * r3 := by rw [hr3, hy3]; ring
    obtain ⟨c, hc⟩ := algebraMap_dvd_of_mul_eq_mul_of_not_dvd hq hqr h
    apply hx3
    have e : algebraMap O O' q * (x3 * c) = algebraMap O O' q * 1 := by
      calc algebraMap O O' q * (x3 * c) = x3 * (algebraMap O O' q * c) := by ring
        _ = x3 * y3 := by rw [← hc]
        _ = algebraMap O O' q * 1 := by rw [← hy3, mul_one]
    exact isUnit_iff_exists_inv.2 ⟨c, mul_left_cancel₀ hq0 e⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact hd

end

theorem isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal {O O' : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing O'] [IsRegularLocalRing O']
    [Algebra O O'] [IsLocalHom (algebraMap O O')] [Module.FaithfullyFlat O O']
    (hm : (maximalIdeal O).map (algebraMap O O') = maximalIdeal O')
    (hres : Function.Surjective (ResidueField.map (algebraMap O O'))) : IsRegularLocalRing O := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  let b := Module.finBasis (ResidueField O) (CotangentSpace O)
  choose y hy using fun i => Ideal.toCotangent_surjective (maximalIdeal O) (b i)
  have hP : IsPartOfRegularSystemOfParameters (fun i => (y i : O)) := by
    refine ⟨fun i => (y i).2, ?_⟩
    have e : (fun i => (maximalIdeal O).toCotangent ⟨(y i : O), (y i).2⟩) = ⇑b := funext fun i => hy i
    rw [e]; exact b.linearIndependent
  obtain ⟨_, hli⟩ := isPartOfRegularSystemOfParameters_map_of_faithfullyFlat hm hres _ hP
  have h1 : Module.finrank (ResidueField O) (CotangentSpace O) ≤
      Module.finrank (ResidueField O') (CotangentSpace O') := by
    have := hli.fintype_card_le_finrank; simpa using this
  have h2 : (Module.finrank (ResidueField O') (CotangentSpace O') : WithBot ℕ∞) = ringKrullDim O' :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace O').1 inferInstance
  have h3 : ringKrullDim O' ≤ ringKrullDim O := by
    have : (maximalIdeal O').LiesOver (maximalIdeal O) := ⟨by ext a; exact (algebraMap_mem_maximalIdeal_iff a).symm⟩
    have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal O) (maximalIdeal O')
    rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
    rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast h
  calc ((Module.finrank (ResidueField O) (CotangentSpace O) : ℕ) : WithBot ℕ∞)
      ≤ (Module.finrank (ResidueField O') (CotangentSpace O') : WithBot ℕ∞) := by exact_mod_cast h1
    _ = ringKrullDim O' := h2
    _ ≤ ringKrullDim O := h3

end FaithfullyFlatRegularParameters

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.FaithfullyFlatRegularParameters

theorem regularMonomialDescendsAlongFlatLocal : RegularMonomialDescendsAlongFlatLocal.{u} := by
  intro O O' _ _ _ _ _ _ _ _ _ _ s x' α' π₀ hm hres hx' hα hπ hrad hdist
  have : Module.FaithfullyFlat O O' := .of_flat_of_isLocalHom
  have hreg : IsRegularLocalRing O := isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal hm hres.2
  obtain ⟨hdO, hUO⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing O
  obtain ⟨hdO', hUO'⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing O'
  have := hdO
  have := hdO'
  have := @hUO hdO
  have := @hUO' hdO'
  refine ⟨hreg, ?_⟩
  have hxp : ∀ l, Prime (x' l) := prime_of_isPartOfRegularSystemOfParameters x' hx'
  have hxm : ∀ l, x' l ∈ maximalIdeal O' := hx'.1
  have hxnu : ∀ l, ¬ IsUnit (x' l) := fun l h => (mem_maximalIdeal _).1 (hxm l) h
  have hd1 : (∏ l, x' l ^ α' l) ∣ algebraMap O O' π₀ := by
    have : algebraMap O O' π₀ ∈ Ideal.span {∏ l, x' l ^ α' l} := hπ ▸ Ideal.mem_span_singleton_self _
    exact Ideal.mem_span_singleton.1 this
  have hd2 : algebraMap O O' π₀ ∣ ∏ l, x' l ^ α' l := by
    have : (∏ l, x' l ^ α' l) ∈ Ideal.span {algebraMap O O' π₀} := hπ.symm ▸ Ideal.mem_span_singleton_self _
    exact Ideal.mem_span_singleton.1 this
  have hprod0 : (∏ l, x' l ^ α' l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hxp l).ne_zero
  have hπ0' : algebraMap O O' π₀ ≠ 0 := fun h => hprod0 (by rw [h] at hd2; exact zero_dvd_iff.1 hd2)
  have hπ0 : π₀ ≠ 0 := fun h => hπ0' (by rw [h, map_zero])
  have key : ∀ l, ∃ q : O, Prime q ∧ ∃ w : O', IsUnit w ∧ algebraMap O O' q = x' l * w := by
    intro l
    have hxl : x' l ∣ algebraMap O O' π₀ :=
      (dvd_pow_self _ (by have := hα l; omega)).trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ l)).trans hd1)
    have hfac := UniqueFactorizationMonoid.factors_prod hπ0
    have hxl' : x' l ∣ ((UniqueFactorizationMonoid.factors π₀).map (algebraMap O O')).prod := by
      rw [← map_multiset_prod]
      exact hxl.trans (map_dvd _ hfac.symm.dvd)
    obtain ⟨q, hqf, hxq⟩ := (hxp l).exists_mem_multiset_map_dvd hxl'
    have hq : Prime q := UniqueFactorizationMonoid.prime_of_factor q hqf
    have hqπ : q ∣ π₀ := UniqueFactorizationMonoid.dvd_of_mem_factors hqf
    have hq0' : algebraMap O O' q ≠ 0 := fun h => hπ0' (by obtain ⟨c, hc⟩ := hqπ; rw [hc, map_mul, h, zero_mul])
    have hR := hrad _ (span_singleton_mem_minimalPrimes_of_dvd hq hqπ hπ0)
    rw [Ideal.map_span, Set.image_singleton] at hR
    obtain ⟨y, hy⟩ := hxq
    refine ⟨q, hq, y, ?_, hy⟩
    by_contra hyu
    have hy0 : y ≠ 0 := fun h => hq0' (by rw [hy, h, mul_zero])
    obtain ⟨r, hri, hry⟩ := WfDvdMonoid.exists_irreducible_factor hyu hy0
    have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.1 hri
    have hyq : y ∣ algebraMap O O' q := Dvd.intro_left _ hy.symm
    have hrprod : r ∣ ∏ l, x' l ^ α' l := hry.trans (hyq.trans ((map_dvd _ hqπ).trans hd2))
    obtain ⟨l2, -, hl2⟩ := (hrp.dvd_finsetProd_iff _).1 hrprod
    have hrx : r ∣ x' l2 := hrp.dvd_of_dvd_pow hl2
    have hxy : x' l2 ∣ y := ((hri.associated_of_dvd (hxp l2).irreducible hrx).symm.dvd).trans hry
    by_cases hl : l2 = l
    · rw [hl] at hxy
      obtain ⟨y2, hy2⟩ := hxy
      have hsq : y * y ∈ Ideal.span {algebraMap O O' q} :=
        Ideal.mem_span_singleton.2 ⟨y2, by rw [hy]; nth_rewrite 1 [hy2]; ring⟩
      have hyq' : y ∈ Ideal.span {algebraMap O O' q} := hR ⟨2, by rw [pow_two]; exact hsq⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hyq'
      apply hxnu l
      have e : y * (x' l * c) = y * 1 := by
        rw [mul_one]; nth_rewrite 2 [hc]; rw [hy]; ring
      exact isUnit_iff_exists_inv.2 ⟨c, mul_left_cancel₀ hy0 e⟩
    · have h1 := comap_span_singleton_eq_of_dvd hq hq0' (hxnu l) ⟨y, hy⟩
      have h2 := comap_span_singleton_eq_of_dvd hq hq0' (hxnu l2) (hxy.trans hyq)
      exact hl (hdist l2 l (h2.trans h1.symm))
  choose x0 _ w hw hx0w using key
  have hx0m : ∀ l, x0 l ∈ maximalIdeal O := fun l =>
    (algebraMap_mem_maximalIdeal_iff _).1 (by rw [hx0w]; exact Ideal.mul_mem_right _ _ (hxm l))
  have e0 : (fun l => algebraMap O O' (x0 l)) = fun l => x' l * w l := funext hx0w
  refine ⟨x0, isPartOfRegularSystemOfParameters_of_map x0 hx0m (by rw [e0]; exact isPartOfRegularSystemOfParameters_mul_isUnit x' w hw hx'),
    fun l => ⟨w l, hw l, hx0w l⟩, ?_⟩
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (Ideal.span {π₀}),
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (Ideal.span {∏ l, x0 l ^ α' l})]
  congr 1
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hπ, map_prod]
  simp only [map_pow, hx0w, mul_pow, Finset.prod_mul_distrib]
  have hu : IsUnit (∏ l, w l ^ α' l) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun l _ => (hw l).pow _)
  exact (Ideal.span_singleton_mul_right_unit hu _).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
