import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtOfNormalCrossingsAt
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace StalkPrimeSpecialization

noncomputable def stalkPrimeOfSpecializes {Y : Scheme.{u}} {t y : Y} (h : t ⤳ y) : PrimeSpectrum (Y.presheaf.stalk y) :=
  ⟨(maximalIdeal (Y.presheaf.stalk t)).comap (Y.presheaf.stalkSpecializes h).hom, inferInstance⟩

theorem fromSpecStalk_stalkPrimeOfSpecializes {Y : Scheme.{u}} {t y : Y} (h : t ⤳ y) : Y.fromSpecStalk y (stalkPrimeOfSpecializes h) = t := by
  have h1 := Scheme.fromSpecStalk_closedPoint (X := Y) (x := t)
  rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h] at h1
  exact h1

theorem specializes_of_stalkPrimeOfSpecializes_le {Y : Scheme.{u}} {t η y : Y} (ht : t ⤳ y) (hη : η ⤳ y)
    (hle : (stalkPrimeOfSpecializes ht).asIdeal ≤ (stalkPrimeOfSpecializes hη).asIdeal) : t ⤳ η := by
  rw [← fromSpecStalk_stalkPrimeOfSpecializes ht, ← fromSpecStalk_stalkPrimeOfSpecializes hη]
  exact ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map (Y.fromSpecStalk y).continuous

theorem mem_support_iff_stalkIdeal_le (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {Y : Scheme.{u}} (I : Y.IdealSheafData) {t y : Y}
    (h : t ⤳ y) : t ∈ I.support ↔ stalkIdeal I y ≤ (stalkPrimeOfSpecializes h).asIdeal := by
  rw [hS Y I t, hI Y I t y h]
  show _ ↔ stalkIdeal I y ≤ (maximalIdeal (Y.presheaf.stalk t)).comap (Y.presheaf.stalkSpecializes h).hom
  rw [← Ideal.map_le_iff_le_comap]
  constructor
  · exact fun hne => IsLocalRing.le_maximalIdeal hne
  · intro hle htop
    exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))

theorem exists_prime_le_of_isSncIdealFamily {O : Type u} [CommRing O] [IsLocalRing O] (P : Ideal O) {ι : Type} (H : ι → Ideal O)
    (hS : IsSncIdealFamily O P H) (j : ι) (q₁ q₂ : Ideal O) [q₁.IsPrime] [q₂.IsPrime]
    (h₁ : H j ≤ q₁) (h₂ : H j ≤ q₂) (p₁ : ¬ P ≤ q₁) (p₂ : ¬ P ≤ q₂) :
    ∃ q : Ideal O, q.IsPrime ∧ H j ≤ q ∧ ¬ P ≤ q ∧ q ≤ q₁ ∧ q ≤ q₂ := by
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, -, huniq, -⟩ := hS
  have key : ∀ q : Ideal O, q.IsPrime → H j ≤ q → ¬ P ≤ q → ∃ k, b k = 0 ∧ a j k ≠ 0 ∧ z k ∈ q := by
    intro q hq hHq hPq
    rw [hH j, Ideal.span_singleton_le_iff_mem] at hHq
    obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hq)).mp hHq
    have hak : a j k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      exact hq.ne_top ((Ideal.eq_top_iff_one _).mpr hk)
    have hzk : z k ∈ q := hq.mem_of_pow_mem _ hk
    refine ⟨k, ?_, hak, hzk⟩
    by_contra hb
    apply hPq
    rw [hP, Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)
    rw [hc]
    exact q.mul_mem_right _ (Ideal.pow_mem_of_mem q hzk (b k) (Nat.pos_of_ne_zero hb))
  obtain ⟨k, hbk, hak, hk1⟩ := key q₁ inferInstance h₁ p₁
  obtain ⟨k', hbk', hak', hk2⟩ := key q₂ inferInstance h₂ p₂
  obtain rfl := huniq j k k' hbk hbk' hak hak'
  have := hreg
  have hpr : Prime (z k) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.GlobalToLocalStrictNormalCrossings.prime_of_isRegularParameterSystem z hz k
  refine ⟨Ideal.span {z k}, (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr, ?_, ?_, ?_, ?_⟩
  · rw [hH j, Ideal.span_singleton_le_span_singleton]
    exact (dvd_pow_self (z k) hak).trans (Finset.dvd_prod_of_mem (fun k => z k ^ a j k) (Finset.mem_univ k))
  · intro hle
    exact p₁ (hle.trans ((Ideal.span_singleton_le_iff_mem _).mpr hk1))
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hk1
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hk2

end StalkPrimeSpecialization

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkPrimeSpecialization in
theorem isLocallyIrreducibleAtOfIsSncAt (hGen : ExistsGeneralizationOfPrimeStalk.{u}) (hIdeal : StalkIdealGeneralizationEqMap.{u}) (hSupp : MemSupportIffStalkIdealNeTop.{u}) : IsLocallyIrreducibleAtOfIsSncAt.{u} := by
  intro Y E ι dd y hy j η₁ η₂ h₁ h₂ s₁ s₂
  have hm : ∀ (I : Y.IdealSheafData) {t : Y} (h : t ⤳ y), t ∈ I.support ↔ stalkIdeal I y ≤ (stalkPrimeOfSpecializes h).asIdeal :=
    fun I _ h => mem_support_iff_stalkIdeal_le hIdeal hSupp I h
  obtain ⟨q, hq, hHq, hPq, hq1, hq2⟩ := exists_prime_le_of_isSncIdealFamily (stalkIdeal E y) (fun j => stalkIdeal (dd j) y) hy j
    (stalkPrimeOfSpecializes s₁).asIdeal (stalkPrimeOfSpecializes s₂).asIdeal ((hm _ s₁).mp h₁.1) ((hm _ s₂).mp h₂.1)
    (fun h => h₁.2 ((hm _ s₁).mpr h)) (fun h => h₂.2 ((hm _ s₂).mpr h))
  have := hq
  obtain ⟨t, ht, hqt⟩ := hGen Y y q
  have hqt' : q = (stalkPrimeOfSpecializes ht).asIdeal := hqt
  subst hqt'
  exact ⟨t, ⟨(hm _ ht).mpr hHq, fun h => hPq ((hm _ ht).mp h)⟩, specializes_of_stalkPrimeOfSpecializes_le ht s₁ hq1, specializes_of_stalkPrimeOfSpecializes_le ht s₂ hq2⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
