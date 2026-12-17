import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SncIdealFamilyPrimeFactors
open AlgebraicGeometry CategoryTheory IsLocalRing Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace SimpleNormalCrossingsComparison

theorem mem_support_iff_stalkSpecializes_mem_maximalIdeal (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {Y : Scheme.{u}} (I : Y.IdealSheafData) {t y : Y} (h : t ⤳ y)
    (g : Y.presheaf.stalk y) (hg : stalkIdeal I y = Ideal.span {g}) :
    t ∈ I.support ↔ (Y.presheaf.stalkSpecializes h).hom g ∈ maximalIdeal (Y.presheaf.stalk t) := by
  rw [hS Y I t, hI Y I t y h, hg, Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_top,
    mem_maximalIdeal, mem_nonunits_iff]

theorem stalkSpecializes_mem_maximalIdeal_of_trans {Y : Scheme.{u}} {η η₁ y : Y} (h₁ : η ⤳ η₁) (h : η₁ ⤳ y) (f : Y.presheaf.stalk y)
    (hf : (Y.presheaf.stalkSpecializes (h₁.trans h)).hom f ∈ maximalIdeal (Y.presheaf.stalk η)) :
    (Y.presheaf.stalkSpecializes h).hom f ∈ maximalIdeal (Y.presheaf.stalk η₁) := by
  by_contra hn
  rw [← TopCat.Presheaf.stalkSpecializes_comp Y.presheaf h₁ h, CommRingCat.hom_comp, RingHom.comp_apply] at hf
  exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hf) ((notMem_maximalIdeal.mp hn).map _)

theorem isSimpleNormalCrossingsAt_of_isSncAt (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {Y : Scheme.{u}} (E : Y.IdealSheafData) {ι : Type}
    (dd : ι → Y.IdealSheafData) (y : Y) (hG : IsSncAt E dd y) :
    IsSimpleNormalCrossingsAt Y ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y)) y := by
  classical
  obtain ⟨hreg, n, z, b, a, hrs, hP, hH, -, -, -⟩ := hG
  refine ⟨hreg, n, z, Finset.univ.filter (fun k => b k ≠ 0 ∨ ∃ j, a j k ≠ 0), hrs.1, hrs.2.symm, ?_⟩
  intro x' h
  have hunit : ∀ c : Fin n → ℕ, IsUnit ((Y.presheaf.stalkSpecializes h).hom (∏ k, z k ^ c k)) ↔
      ∀ k, c k ≠ 0 → IsUnit ((Y.presheaf.stalkSpecializes h).hom (z k)) := by
    intro c
    rw [map_prod, IsUnit.prod_univ_iff]
    refine forall_congr' fun k => ?_
    rw [map_pow]
    by_cases hc : c k = 0
    · simp [hc]
    · simp [hc, isUnit_pow_iff hc]
  have hE : x' ∉ (E.support : Set Y) ↔ IsUnit ((Y.presheaf.stalkSpecializes h).hom (∏ k, z k ^ b k)) := by
    rw [SetLike.mem_coe, mem_support_iff_stalkSpecializes_mem_maximalIdeal hI hS E h _ hP, mem_maximalIdeal, mem_nonunits_iff, not_not]
  have hD : ∀ j, x' ∉ ((dd j).support : Set Y) ↔ IsUnit ((Y.presheaf.stalkSpecializes h).hom (∏ k, z k ^ a j k)) :=
    fun j => by rw [SetLike.mem_coe, mem_support_iff_stalkSpecializes_mem_maximalIdeal hI hS (dd j) h _ (hH j), mem_maximalIdeal, mem_nonunits_iff, not_not]
  have goalR : IsUnit ((Y.presheaf.stalkSpecializes h) (∏ i ∈ Finset.univ.filter (fun k => b k ≠ 0 ∨ ∃ j, a j k ≠ 0), z i)) ↔
      ∀ k, (b k ≠ 0 ∨ ∃ j, a j k ≠ 0) → IsUnit ((Y.presheaf.stalkSpecializes h).hom (z k)) := by
    change IsUnit ((Y.presheaf.stalkSpecializes h).hom _) ↔ _
    rw [map_prod, IsUnit.prod_iff]
    simp
  rw [goalR, Set.mem_union, not_or, Set.mem_iUnion, not_exists, hE, hunit]
  simp only [hD, hunit]
  constructor
  · rintro ⟨h1, h2⟩ k (hk | ⟨j, hj⟩)
    · exact h1 k hk
    · exact h2 j k hj
  · intro h'
    exact ⟨fun k hk => h' k (Or.inl hk), fun j k hk => h' k (Or.inr ⟨j, hk⟩)⟩

theorem isSncAt_of_isSimpleNormalCrossingsAt (hGen : ExistsGeneralizationOfPrimeStalk.{u}) (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {Y : Scheme.{u}} (E : Y.IdealSheafData) {ι : Type}
    (dd : ι → Y.IdealSheafData) (y : Y) (hEp : (stalkIdeal E y).IsPrincipal)
    (hdp : ∀ j, (stalkIdeal (dd j) y).IsPrincipal)
    (hgood : ∀ t : Y, t ⤳ y → t ∉ E.support → IsSncAt E dd t)
    (hsep : ∀ j, IsLocallyIrreducibleAt Y (E.support : Set Y) ((dd j).support : Set Y) y)
    (hP : IsSimpleNormalCrossingsAt Y ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y)) y) : IsSncAt E dd y := by
  obtain ⟨hreg, n, z, S, hspan, hdim, hD⟩ := hP
  obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (Y.presheaf.stalk y)
  have := hdom
  have : UniqueFactorizationMonoid (Y.presheaf.stalk y) := hufd
  have hrs : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (Y.presheaf.stalk y) n z := ⟨hspan, hdim.symm⟩
  have hz : ∀ k, Prime (z k) := prime_of_isRegularParameterSystem z hrs
  have hinj : ∀ k l, Associated (z k) (z l) → k = l := fun k l h => eq_of_associated_of_isRegularParameterSystem z hrs h
  have hform : ∀ I : Y.IdealSheafData, (stalkIdeal I y).IsPrincipal →
      (∀ t : Y, t ∈ I.support → t ∈ (E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y)) →
      ∃ c : Fin n → ℕ, stalkIdeal I y = Ideal.span {∏ k, z k ^ c k} := by
    intro I hIp hID
    obtain ⟨⟨g, hg⟩⟩ := hIp
    rw [Ideal.submodule_span_eq] at hg
    obtain ⟨c, hc⟩ := exists_span_eq_span_prod_pow_of_forall_prime z hz S g (fun q hq hgq => by
      have := hq
      obtain ⟨t, h, hqt⟩ := hGen Y y q
      subst hqt
      have ht : t ∈ I.support := (mem_support_iff_stalkSpecializes_mem_maximalIdeal hI hS I h g hg).mpr hgq
      have h2 := (hD t h).not.mp (not_not.mpr (hID t ht))
      exact (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h2))
    exact ⟨c, hg.trans hc⟩
  obtain ⟨b, hb⟩ := hform E hEp (fun t ht => Or.inl ht)
  choose a ha using fun j => hform (dd j) (hdp j) (fun t ht => Or.inr (Set.mem_iUnion.mpr ⟨j, ht⟩))
  have hpt : ∀ k, ∃ (t : Y) (h : t ⤳ y), ∀ f : Y.presheaf.stalk y,
      (Y.presheaf.stalkSpecializes h).hom f ∈ maximalIdeal (Y.presheaf.stalk t) ↔ z k ∣ f := by
    intro k
    have : (Ideal.span {z k}).IsPrime := (Ideal.span_singleton_prime (hz k).ne_zero).mpr (hz k)
    obtain ⟨t, h, hq⟩ := hGen Y y (Ideal.span {z k})
    refine ⟨t, h, fun f => ?_⟩
    rw [← Ideal.mem_span_singleton, hq, Ideal.mem_comap]
  have hoffE : ∀ k, b k = 0 → ∀ (t : Y) (h : t ⤳ y), (∀ f : Y.presheaf.stalk y,
      (Y.presheaf.stalkSpecializes h).hom f ∈ maximalIdeal (Y.presheaf.stalk t) ↔ z k ∣ f) → t ∉ E.support := by
    intro k hbk t h hm ht
    rw [mem_support_iff_stalkSpecializes_mem_maximalIdeal hI hS E h _ hb, hm, prime_dvd_prod_pow_iff z hz hinj] at ht
    exact ht hbk
  have honD : ∀ j k, a j k ≠ 0 → ∀ (t : Y) (h : t ⤳ y), (∀ f : Y.presheaf.stalk y,
      (Y.presheaf.stalkSpecializes h).hom f ∈ maximalIdeal (Y.presheaf.stalk t) ↔ z k ∣ f) → t ∈ (dd j).support := by
    intro j k hjk t h hm
    rw [mem_support_iff_stalkSpecializes_mem_maximalIdeal hI hS (dd j) h _ (ha j), hm, prime_dvd_prod_pow_iff z hz hinj]
    exact hjk
  have hhor : ∀ k, b k = 0 → ∀ j j', a j k ≠ 0 → a j' k ≠ 0 → a j k = 1 ∧ j = j' := by
    intro k hbk j j' hj hj'
    obtain ⟨t, h, hm⟩ := hpt k
    have hG := hgood t h (hoffE k hbk t h hm)
    have hEt : stalkIdeal E t = ⊤ := by
      rw [hI Y E t y h, hb, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top,
        ← notMem_maximalIdeal, hm, prime_dvd_prod_pow_iff z hz hinj, not_not]
      exact hbk
    have hdt : ∀ j, stalkIdeal (dd j) t =
        Ideal.span {((Y.presheaf.stalkSpecializes h).hom (z k)) ^ a j k} := by
      intro j
      rw [hI Y (dd j) t y h, ha j, Ideal.map_span, Set.image_singleton]
      refine span_map_prod_pow_eq_of_isUnit _ z k (fun i hik => ?_) (a j)
      rw [← notMem_maximalIdeal, hm]
      intro hd
      exact hik (hinj k i ((hz k).associated_of_dvd (hz i) hd)).symm
    unfold IsSncAt at hG
    rw [hEt] at hG
    exact eq_one_and_eq_of_isSncIdealFamily_top _ hG _ ((hm _).mpr dvd_rfl) j j' _ _ hj hj' (hdt j) (hdt j')
  have hc2 : ∀ j k k', b k = 0 → b k' = 0 → a j k ≠ 0 → a j k' ≠ 0 → k = k' := by
    intro j k k' hbk hbk' hjk hjk'
    obtain ⟨t₁, h₁, hm₁⟩ := hpt k
    obtain ⟨t₂, h₂, hm₂⟩ := hpt k'
    obtain ⟨η, ⟨hηC, -⟩, hη₁, hη₂⟩ := hsep j t₁ t₂ ⟨honD j k hjk t₁ h₁ hm₁, hoffE k hbk t₁ h₁ hm₁⟩
      ⟨honD j k' hjk' t₂ h₂ hm₂, hoffE k' hbk' t₂ h₂ hm₂⟩ h₁ h₂
    have hηy : η ⤳ y := hη₁.trans h₁
    have hd : (Y.presheaf.stalkSpecializes hηy).hom (∏ i, z i ^ a j i) ∈ maximalIdeal (Y.presheaf.stalk η) :=
      (mem_support_iff_stalkSpecializes_mem_maximalIdeal hI hS (dd j) hηy _ (ha j)).mp hηC
    obtain ⟨i, -, hi⟩ := (prod_pow_mem_prime_iff z (a j)
      ((maximalIdeal (Y.presheaf.stalk η)).comap (Y.presheaf.stalkSpecializes hηy).hom)).mp hd
    have hi₁ : z k ∣ z i := (hm₁ _).mp (stalkSpecializes_mem_maximalIdeal_of_trans hη₁ h₁ _ hi)
    have hi₂ : z k' ∣ z i := (hm₂ _).mp (stalkSpecializes_mem_maximalIdeal_of_trans hη₂ h₂ _ hi)
    exact (hinj k i ((hz k).associated_of_dvd (hz i) hi₁)).trans
      (hinj k' i ((hz k').associated_of_dvd (hz i) hi₂)).symm
  unfold IsSncAt IsSncIdealFamily
  refine ⟨hreg, n, z, b, a, hrs, hb, ha, ?_, hc2, ?_⟩
  · intro j k hbk
    by_cases hjk : a j k = 0
    · omega
    · exact (hhor k hbk j j hjk hjk).1.le
  · intro j j' k hbk hj hj'
    exact (hhor k hbk j j' hj hj').2

end SimpleNormalCrossingsComparison

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison in
theorem isSncAtIffIsSimpleNormalCrossingsAt (hGen : ExistsGeneralizationOfPrimeStalk.{u}) (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) : IsSncAtIffIsSimpleNormalCrossingsAt.{u} := by
  intro Y _ E ι _ dd y hEp hdp hgood hsep
  exact ⟨isSimpleNormalCrossingsAt_of_isSncAt hI hS E dd y, isSncAt_of_isSimpleNormalCrossingsAt hGen hI hS E dd y hEp hdp hgood hsep⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
