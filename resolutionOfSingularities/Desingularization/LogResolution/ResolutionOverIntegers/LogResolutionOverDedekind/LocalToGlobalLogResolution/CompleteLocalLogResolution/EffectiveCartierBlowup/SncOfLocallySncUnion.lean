import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.PowerSeriesLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsAtOfFamilyAt
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMulMonomial
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncOfRegularParameters

theorem prime_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) (k : Fin n) : Prime (r k) := by
  have hm : r k ∈ maximalIdeal R := h.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.PrimeCoordinateFactorization.prime_of_mem_maximalIdeal_of_notMem_sq hm ?_
  intro hsq
  have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem r h
  have h1 := hI.2 (Pi.single k 1) (by
    rw [Finset.sum_eq_single k]
    · simpa using hsq
    · intro b _ hb
      simp [hb]
    · simp) k
  simp at h1

theorem span_eq_span_prod_pow_of_forall_prime {O : Type u} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O] {n : ℕ} (z : Fin n → O)
    (hz : ∀ k, Prime (z k)) (S : Finset (Fin n)) (x : O)
    (hx : ∀ q : Ideal O, q.IsPrime → x ∈ q → ∏ i ∈ S, z i ∈ q) :
    ∃ b : Fin n → ℕ, Ideal.span {x} = Ideal.span {∏ k, z k ^ b k} := by
  have hx0 : x ≠ 0 := by
    intro h0
    have := hx ⊥ Ideal.isPrime_bot (h0 ▸ Ideal.zero_mem _)
    rw [Ideal.mem_bot, Finset.prod_eq_zero_iff] at this
    obtain ⟨i, -, hi⟩ := this
    exact (hz i).ne_zero hi
  have hpr : ∀ p : O, Prime p → p ∣ x → ∃ k, Associated p (z k) := by
    intro p hp hpx
    have hI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have h1 := hx _ hI (Ideal.mem_span_singleton.mpr hpx)
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).mp h1
    exact ⟨i, hp.associated_of_dvd (hz i) hi⟩
  suffices key : ∀ y : O, y ≠ 0 → (∀ p : O, Prime p → p ∣ y → ∃ k, Associated p (z k)) →
      ∃ b : Fin n → ℕ, Associated y (∏ k, z k ^ b k) by
    obtain ⟨b, hb⟩ := key x hx0 hpr
    exact ⟨b, Ideal.span_singleton_eq_span_singleton.mpr hb⟩
  intro y
  induction y using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ y hu =>
    intro _ _
    exact ⟨0, by simpa using associated_one_iff_isUnit.mpr hu⟩
  | h₃ y p hy0 hp ih =>
    intro hpy hprime
    obtain ⟨k, hk⟩ := hprime p hp (dvd_mul_right p y)
    obtain ⟨b, hb⟩ := ih hy0 (fun q hq hqy => hprime q hq (dvd_mul_of_dvd_right hqy p))
    refine ⟨b + Pi.single k 1, ?_⟩
    have e : ∏ i, z i ^ (b + Pi.single k 1 : Fin n → ℕ) i = z k * ∏ i, z i ^ b i := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      rw [Finset.prod_eq_single k]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [e]
    exact hk.mul_mul hb

theorem isSncIdealFamily_of_isRegularParameterSystem {O : Type u} [CommRing O] [IsLocalRing O] (hreg : IsRegularLocalRing O) {n : ℕ} (r : Fin n → O)
    (hr : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n r) (b : Fin n → ℕ) {m : ℕ} (H : Fin m → Ideal O)
    (T : Set (Fin m)) (g : T → Fin n) (hg : Function.Injective g)
    (hT : ∀ i (h : i ∈ T), H i = Ideal.span {r (g ⟨i, h⟩)}) (hT' : ∀ i, i ∉ T → H i = ⊤) (P : Ideal O)
    (hP : P = Ideal.span {∏ k, r k ^ b k}) : IsSncIdealFamily O P H := by
  classical
  let a : Fin m → Fin n → ℕ := fun i k => if h : i ∈ T then (if g ⟨i, h⟩ = k then 1 else 0) else 0
  have ha1 : ∀ i k, a i k ≤ 1 := by
    intro i k; simp only [a]; split_ifs <;> simp
  have ha2 : ∀ i k, a i k ≠ 0 → ∃ h : i ∈ T, g ⟨i, h⟩ = k := by
    intro i k hk
    simp only [a] at hk
    split_ifs at hk with h1 h2
    · exact ⟨h1, h2⟩
    all_goals simp at hk
  refine ⟨hreg, n, r, b, a, hr, hP, fun i => ?_, fun j k _ => ha1 j k, ?_, ?_⟩
  · by_cases h : i ∈ T
    · have hprod : ∏ k, r k ^ a i k = r (g ⟨i, h⟩) := by
        rw [Finset.prod_eq_single (g ⟨i, h⟩)]
        · simp [a, h]
        · intro k _ hk
          have : ¬ g ⟨i, h⟩ = k := fun e => hk e.symm
          simp [a, h, this]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [hT i h, hprod]
    · rw [hT' i h]
      simp [a, h]
  · intro j k k' _ _ hk hk'
    obtain ⟨h1, e1⟩ := ha2 j k hk
    obtain ⟨h2, e2⟩ := ha2 j k' hk'
    rw [← e1, ← e2]
  · intro j j' k _ hk hk'
    obtain ⟨h1, e1⟩ := ha2 j k hk
    obtain ⟨h2, e2⟩ := ha2 j' k hk'
    exact congrArg Subtype.val (hg (e1.trans e2.symm))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncOfRegularParameters

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Scheme Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.LocalToGlobalStrictNormalCrossings

theorem SncOfRegularParameters.stalkIdeal_vanishingIdeal_eq_top_of_not_mem (hS : MemSupportIffStalkIdealNeTop.{u}) {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (x : X)
    (hx : x ∉ (T : Set X)) : stalkIdeal (IdealSheafData.vanishingIdeal T) x = ⊤ := by
  by_contra h
  have h2 := (hS X _ x).2 h
  have h3 : x ∈ ((IdealSheafData.vanishingIdeal T).support : Set X) := h2
  rw [IdealSheafData.coe_support_vanishingIdeal] at h3
  exact hx h3

theorem SncOfRegularParameters.stalkIdeal_top (hS : MemSupportIffStalkIdealNeTop.{u}) {X : Scheme.{u}} (x : X) : stalkIdeal (⊤ : X.IdealSheafData) x = ⊤ := by
  by_contra h
  have h2 := (hS X ⊤ x).2 h
  rw [IdealSheafData.support_top] at h2
  exact h2

theorem isSncAtOfIsLocallySncUnionAt (hV : MemStalkVanishingIdealIff.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) (hG : ExistsGeneralizationOfPrimeStalk.{u}) (hI : StalkIdealGeneralizationEqMap.{u}) : IsSncAtOfIsLocallySncUnionAt.{u} := by
  classical
  intro X _ E hE m D x hD
  obtain ⟨q, V, U, hxU, hEU, hL⟩ := hD
  obtain ⟨hreg, n, r, e, hr, hLi⟩ := hL
  have : IsRegularLocalRing (X.presheaf.stalk x) := hreg
  obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.regularLocalRingsAreFactorial.{u} (X.presheaf.stalk x)
  have := hdom
  have : UniqueFactorizationMonoid (X.presheaf.stalk x) := hufd
  have memR : ∀ i : Fin m, x ∈ D i → x ∈ Fin.append V D (Fin.natAdd q i) := fun i h => by
    rw [Fin.append_right]; exact h
  have memL : ∀ j : Fin q, x ∈ V j → x ∈ Fin.append V D (Fin.castAdd m j) := fun j h => by
    rw [Fin.append_left]; exact h
  let T : Set (Fin m) := {i | x ∈ D i}
  let g : T → Fin n := fun i => e ⟨Fin.natAdd q i.1, memR i.1 i.2⟩
  have hg : Function.Injective g := by
    intro i j h
    have h1 := e.injective h
    have h2 := congrArg (fun s => (s.1 : ℕ)) h1
    simp only [Fin.val_natAdd] at h2
    exact Subtype.ext (Fin.ext (by omega))
  have hT : ∀ i (h : i ∈ T), stalkIdeal (IdealSheafData.vanishingIdeal (D i)) x = Ideal.span {r (g ⟨i, h⟩)} := by
    intro i h
    have := hLi ⟨Fin.natAdd q i, memR i h⟩
    simp only [Fin.append_right] at this
    exact this
  have hT' : ∀ i, i ∉ T → stalkIdeal (IdealSheafData.vanishingIdeal (D i)) x = ⊤ :=
    fun i h => SncOfRegularParameters.stalkIdeal_vanishingIdeal_eq_top_of_not_mem hS (D i) x h
  refine ⟨?_, SncOfRegularParameters.isSncIdealFamily_of_isRegularParameterSystem hreg r hr 0 _ T g hg hT hT' _ (by rw [SncOfRegularParameters.stalkIdeal_top hS x]; simp)⟩
  obtain ⟨U0, f, hxU0, -, hf⟩ := hE x
  have hst : stalkIdeal E x = Ideal.span {(X.presheaf.germ U0.1 x hxU0).hom f} := by
    rw [stalkIdeal_eq_map_germ E U0 x hxU0, hf, Ideal.map_span, Set.image_singleton]
  let S : Finset (Fin n) := Finset.univ.filter
    (fun k => ∃ j : Fin q, ∃ h : x ∈ V j, e ⟨Fin.castAdd m j, memL j h⟩ = k)
  have hprime : ∀ Q : Ideal (X.presheaf.stalk x), Q.IsPrime → (X.presheaf.germ U0.1 x hxU0).hom f ∈ Q →
      ∏ i ∈ S, r i ∈ Q := by
    intro Q hQ hfQ
    obtain ⟨t, hts, hQt⟩ := hG X x Q
    rw [hQt] at hfQ ⊢
    have ht : t ∈ E.support := by
      apply (hS X E t).2
      rw [hI X E t x hts, hst, Ideal.map_span, Set.image_singleton]
      intro htop
      rw [Ideal.span_singleton_eq_top] at htop
      exact (mem_maximalIdeal _).1 (Ideal.mem_comap.1 hfQ) htop
    have htU : t ∈ U := hts.mem_open U.isOpen hxU
    have htV : t ∈ (⋃ j, (V j : Set X)) ∩ U := by rw [← hEU]; exact ⟨ht, htU⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 htV.1
    have hxj : x ∈ V j := hts.mem_closed (V j).isClosed hj
    have hrj : r (e ⟨Fin.castAdd m j, memL j hxj⟩) ∈ stalkIdeal (IdealSheafData.vanishingIdeal (V j)) x := by
      have := hLi ⟨Fin.castAdd m j, memL j hxj⟩
      simp only [Fin.append_left] at this
      rw [this]; exact Ideal.mem_span_singleton_self _
    have hmem := (hV X (V j) x _).1 hrj t hts hj
    have hkS : e ⟨Fin.castAdd m j, memL j hxj⟩ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hxj, rfl⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem r hkS
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_comap.2 hmem)
  obtain ⟨b, hb⟩ := SncOfRegularParameters.span_eq_span_prod_pow_of_forall_prime r (SncOfRegularParameters.prime_of_isRegularParameterSystem r hr) S _ hprime
  exact SncOfRegularParameters.isSncIdealFamily_of_isRegularParameterSystem hreg r hr b _ T g hg hT hT' _ (hst.trans hb)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
