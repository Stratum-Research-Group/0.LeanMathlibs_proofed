import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.GeneralizationPrime
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace MaximalPointsOffSupport

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization

def IsMaximalPointOffSupport {W : Scheme.{u}} (E : W.IdealSheafData) {m : ℕ} (dd : Fin m → W.IdealSheafData) (i : Fin m) (η : W) : Prop :=
  η ∈ (dd i).support ∧ η ∉ E.support ∧ ∀ y, y ⤳ η → y ∈ (dd i).support → y = η

theorem isMaximalPointOffSupport_unique (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {W : Scheme.{u}} (E : W.IdealSheafData) {m : ℕ}
    (dd : Fin m → W.IdealSheafData) (η : W) (hG : IsSncAt E dd η) {i i' : Fin m} (h1 : IsMaximalPointOffSupport E dd i η)
    (h2 : IsMaximalPointOffSupport E dd i' η) : i = i' := by
  have hK := stalk_generalization_correspondence.{u}
  obtain ⟨hreg, n, z, b, a, hz, hE, hdd, -, -, h6⟩ := hG
  have : IsRegularLocalRing (W.presheaf.stalk η) := hreg
  replace hdd : ∀ j, stalkIdeal (dd j) η = Ideal.span {∏ k, z k ^ a j k} := hdd
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hEt : stalkIdeal E η = ⊤ := by
      by_contra hne
      exact h1.2.1 ((hS W E η).2 hne)
    rw [hE] at hEt
    exact (ne_top_iff_le_maximalIdeal _).2 (le_trans (span_prod_pow_le_span z b hk)
      ((Ideal.span_singleton_le_iff_mem _).2 (mem_maximalIdeal z hz k))) hEt
  have key : ∀ j, IsMaximalPointOffSupport E dd j η → ∃ k, a j k ≠ 0 ∧ Ideal.span {z k} = generalizationPrime (specializes_rfl : η ⤳ η) := by
    intro j hj
    have hne : stalkIdeal (dd j) η ≠ ⊤ := (hS W (dd j) η).1 hj.1
    rw [hdd j, ne_top_iff_le_maximalIdeal, Ideal.span_singleton_le_iff_mem] at hne
    obtain ⟨k, hk, -⟩ := exists_mem_of_prod_pow_mem z (a j) (maximalIdeal _) hne
    refine ⟨k, hk, ?_⟩
    obtain ⟨y, hy, hyP⟩ := hK.2.2.2.1 W η (Ideal.span {z k}) (span_singleton_isPrime z hz k)
    have hyd : y ∈ (dd j).support :=
      (mem_support_iff_stalkIdeal_le_generalizationPrime hI hS (dd j) hy).2 (by rw [hdd j, hyP]; exact span_prod_pow_le_span z (a j) hk)
    have hyη := hj.2.2 y hy hyd
    subst hyη
    exact hyP.symm
  obtain ⟨k, hk, e1⟩ := key i h1
  obtain ⟨k', hk', e2⟩ := key i' h2
  have hm : z k ∈ Ideal.span {z k'} := by
    rw [e2, ← e1]
    exact Ideal.mem_span_singleton_self _
  have hkk : k = k' := eq_of_mem_span_singleton z hz hm
  subst hkk
  exact h6 i i' k (hb k) hk hk'

theorem exists_mem_generalizationPrime_of_mem_support_not_mem (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {W : Scheme.{u}} (E : W.IdealSheafData) {m : ℕ}
    (dd : Fin m → W.IdealSheafData) {w : W} {n : ℕ} (z : Fin n → W.presheaf.stalk w) (b : Fin n → ℕ)
    (a : Fin m → Fin n → ℕ) (hE : stalkIdeal E w = Ideal.span {∏ k, z k ^ b k})
    (hdd : ∀ j, stalkIdeal (dd j) w = Ideal.span {∏ k, z k ^ a j k}) (i : Fin m) {y : W} (hy : y ⤳ w)
    (hyd : y ∈ (dd i).support) (hyE : y ∉ E.support) : ∃ k, a i k ≠ 0 ∧ b k = 0 ∧ z k ∈ generalizationPrime hy := by
  have := generalizationPrime_isPrime hy
  have h1 := (mem_support_iff_stalkIdeal_le_generalizationPrime hI hS (dd i) hy).1 hyd
  rw [hdd i, Ideal.span_singleton_le_iff_mem] at h1
  obtain ⟨k, hk, hzk⟩ := exists_mem_of_prod_pow_mem z (a i) _ h1
  refine ⟨k, hk, ?_, hzk⟩
  by_contra hb
  refine hyE ((mem_support_iff_stalkIdeal_le_generalizationPrime hI hS E hy).2 ?_)
  rw [hE, Ideal.span_singleton_le_iff_mem]
  obtain ⟨c, hc⟩ := dvd_prod_pow z b hb
  rw [hc]
  exact Ideal.mul_mem_right c _ hzk

theorem exists_generalizationPrime_eq_span_of_mem_support (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {W : Scheme.{u}} (E : W.IdealSheafData) {w : W}
    [IsRegularLocalRing (W.presheaf.stalk w)] {n : ℕ} (z : Fin n → W.presheaf.stalk w) (b : Fin n → ℕ)
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (W.presheaf.stalk w) n z)
    (hE : stalkIdeal E w = Ideal.span {∏ k, z k ^ b k}) {η : W} (h : η ⤳ w) (hηE : η ∈ (E.support : Set W))
    (hmax : ∀ y ∈ (E.support : Set W), y ⤳ η → y = η) : ∃ k, generalizationPrime h = Ideal.span {z k} := by
  have hK := stalk_generalization_correspondence.{u}
  have := generalizationPrime_isPrime h
  have h1 := (mem_support_iff_stalkIdeal_le_generalizationPrime hI hS E h).1 hηE
  rw [hE, Ideal.span_singleton_le_iff_mem] at h1
  obtain ⟨k, hk, hzk⟩ := exists_mem_of_prod_pow_mem z b _ h1
  obtain ⟨y, hy, hyP⟩ := hK.2.2.2.1 W w (Ideal.span {z k}) (span_singleton_isPrime z hz k)
  have hyη : y ⤳ η := (specializes_iff_generalizationPrime_le hy h).2 (by rw [hyP, Ideal.span_singleton_le_iff_mem]; exact hzk)
  have hyE : y ∈ E.support := (mem_support_iff_stalkIdeal_le_generalizationPrime hI hS E hy).2 (by rw [hE, hyP]; exact span_prod_pow_le_span z b hk)
  have hyη' := hmax y hyE hyη
  subst hyη'
  exact ⟨k, hyP⟩

theorem exists_isMaximalPointOffSupport_stalkIdeal_eq_span (hV : MemStalkVanishingIdealIff.{u}) (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {W : Scheme.{u}} [IsNoetherian W]
    (E : W.IdealSheafData) {m : ℕ} (dd : Fin m → W.IdealSheafData) {w : W} [IsRegularLocalRing (W.presheaf.stalk w)]
    {n : ℕ} (z : Fin n → W.presheaf.stalk w) (b : Fin n → ℕ) (a : Fin m → Fin n → ℕ)
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (W.presheaf.stalk w) n z)
    (hE : stalkIdeal E w = Ideal.span {∏ k, z k ^ b k})
    (hdd : ∀ j, stalkIdeal (dd j) w = Ideal.span {∏ k, z k ^ a j k})
    (h5 : ∀ j k k', b k = 0 → b k' = 0 → a j k ≠ 0 → a j k' ≠ 0 → k = k') (i : Fin m)
    (hw : w ∈ closure (((dd i).support : Set W) \ (E.support : Set W))) :
    ∃ (η : W) (hη : η ⤳ w), IsMaximalPointOffSupport E dd i η ∧
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure (((dd i).support : Set W) \ (E.support : Set W)), isClosed_closure⟩) w = generalizationPrime hη ∧
        ∃ k, generalizationPrime hη = Ideal.span {z k} := by
  have hK := stalk_generalization_correspondence.{u}
  have hA : IsClosed ((dd i).support : Set W) := (dd i).support.isClosed
  have hT : IsClosed (E.support : Set W) := E.support.isClosed
  obtain ⟨y0, hy0d, hy0E, hy0⟩ := exists_specializes_of_mem_closure_diff _ _ hA hT hw
  obtain ⟨k, hk, hbk, -⟩ := exists_mem_generalizationPrime_of_mem_support_not_mem hI hS E dd z b a hE hdd i hy0 hy0d hy0E
  have huniq : ∀ {y : W} (hy : y ⤳ w), y ∈ (dd i).support → y ∉ E.support → z k ∈ generalizationPrime hy := by
    intro y hy hyd hyE
    obtain ⟨k', hk', hbk', hz'⟩ := exists_mem_generalizationPrime_of_mem_support_not_mem hI hS E dd z b a hE hdd i hy hyd hyE
    rwa [h5 i k k' hbk hbk' hk hk']
  have := span_singleton_isPrime z hz k
  obtain ⟨η, hη, hηP⟩ := hK.2.2.2.1 W w (Ideal.span {z k}) this
  have hηd : η ∈ (dd i).support :=
    (mem_support_iff_stalkIdeal_le_generalizationPrime hI hS (dd i) hη).2 (by rw [hdd i, hηP]; exact span_prod_pow_le_span z (a i) hk)
  have hηE : η ∉ E.support := by
    intro hc
    have h1 := (mem_support_iff_stalkIdeal_le_generalizationPrime hI hS E hη).1 hc
    rw [hE, hηP, Ideal.span_singleton_le_iff_mem] at h1
    obtain ⟨l, hl, hzl⟩ := exists_mem_of_prod_pow_mem z b _ h1
    exact hl (by rw [eq_of_mem_span_singleton z hz hzl]; exact hbk)
  have hmax : ∀ y, y ⤳ η → y ∈ (dd i).support → y = η := by
    intro y hyη hyd
    have hyw : y ⤳ w := hyη.trans hη
    have hyE : y ∉ E.support := fun hc => hηE (hyη.mem_closed hT hc)
    have hle : generalizationPrime hyw ≤ generalizationPrime hη := (specializes_iff_generalizationPrime_le hyw hη).1 hyη
    have hge : generalizationPrime hη ≤ generalizationPrime hyw := by
      rw [hηP, Ideal.span_singleton_le_iff_mem]
      exact huniq hyw hyd hyE
    exact hK.2.2.2.2 W w y η hyw hη (le_antisymm hle hge)
  refine ⟨η, hη, ⟨hηd, hηE, hmax⟩, ?_, k, hηP⟩
  apply le_antisymm
  · intro f hf
    exact (mem_stalkIdeal_vanishingIdeal_iff hV _ w f).1 hf η hη
      (subset_closure (s := ((dd i).support : Set W) \ (E.support : Set W)) ⟨hηd, hηE⟩)
  · rw [hηP, Ideal.span_singleton_le_iff_mem, mem_stalkIdeal_vanishingIdeal_iff hV]
    intro t ht htC
    obtain ⟨y1, hy1d, hy1E, hy1⟩ := exists_specializes_of_mem_closure_diff _ _ hA hT htC
    have hy1w : y1 ⤳ w := hy1.trans ht
    exact (specializes_iff_generalizationPrime_le hy1w ht).1 hy1 (huniq hy1w hy1d hy1E)

end MaximalPointsOffSupport

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.MaximalPointsOffSupport in
theorem existsComponentsSncOfIsSncAt (hV : MemStalkVanishingIdealIff.{u}) (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) : ExistsComponentsSncOfIsSncAt.{u} := by
  intro W _ E m dd hG
  have hT : IsClosed (E.support : Set W) := E.support.isClosed
  obtain ⟨q, e, heinj, he, hcov⟩ := exists_maximal_points_of_isClosed W _ hT
  let V : Fin q → Closeds W := fun j => ⟨closure {e j}, isClosed_closure⟩
  refine ⟨q, V, fun j => isIrreducible_singleton.closure, ?_, fun w => ?_⟩
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun j => closure_minimal (Set.singleton_subset_iff.2 (he j).1) hT
    · intro x hx
      obtain ⟨j, hj⟩ := hcov x hx
      exact Set.mem_iUnion.2 ⟨j, specializes_iff_mem_closure.mp hj⟩
  obtain ⟨hreg, n, z, b, a, hz, hE, hdd, -, h5, -⟩ := hG w
  have : IsRegularLocalRing (W.presheaf.stalk w) := hreg
  refine isStrictNormalCrossingsFamilyAt_of_generalizationPrime _ w hreg n z hz
    (Fin.append (fun j η => η = e j) (fun i η => IsMaximalPointOffSupport E dd i η)) ?_ ?_
  · intro i i' η
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) i' <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro h1 h2
    · rw [heinj (h1.symm.trans h2)]
    · subst h1
      exact absurd (he j).1 h2.2.1
    · subst h2
      exact absurd (he j').1 h1.2.1
    · rw [isMaximalPointOffSupport_unique hI hS E dd η (hG η) h1 h2]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right] <;> intro hw
    · have h : e j ⤳ w := specializes_iff_mem_closure.mpr hw
      obtain ⟨k, hk⟩ := exists_generalizationPrime_eq_span_of_mem_support hI hS E z b hz hE h (he j).1 (he j).2
      exact ⟨e j, h, rfl, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization.stalk_generalization_correspondence.2.1 W (V j) (e j) w isGenericPoint_closure h, k, hk⟩
    · exact exists_isMaximalPointOffSupport_stalkIdeal_eq_span hV hI hS E dd z b a hz hE hdd h5 j hw

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
