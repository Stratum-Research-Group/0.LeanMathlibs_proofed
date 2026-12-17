import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.PowerSeriesLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.GeneralizationPoint
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMulMonomial
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace MaximalPointsOffSupport

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization

theorem prime_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) (k : Fin n) : Prime (r k) := by
  have hm : r k ∈ IsLocalRing.maximalIdeal R := h.1 ▸ Ideal.subset_span ⟨k, rfl⟩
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

theorem span_singleton_isPrime {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) (k : Fin n) : (Ideal.span {r k}).IsPrime :=
  (Ideal.span_singleton_prime (prime_of_isRegularParameterSystem r h k).ne_zero).2 (prime_of_isRegularParameterSystem r h k)

theorem eq_of_mem_span_singleton {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) {k l : Fin n} (hm : r l ∈ Ideal.span {r k}) : l = k := by
  by_contra hlk
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
  have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem r h
  have hs : ∑ i, ((Pi.single l (1 : R) - Pi.single k c : Fin n → R)) i * r i = 0 := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp [hc]
  have h1 := hI.2 _ (by rw [hs]; exact Ideal.zero_mem _) l
  simp [hlk] at h1

theorem mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) (k : Fin n) : r k ∈ maximalIdeal R :=
  h.1 ▸ Ideal.subset_span ⟨k, rfl⟩

theorem exists_mem_of_prod_pow_mem {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (b : Fin n → ℕ) (P : Ideal R) [hP : P.IsPrime]
    (h : ∏ k, z k ^ b k ∈ P) : ∃ k, b k ≠ 0 ∧ z k ∈ P := by
  obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).1 h
  refine ⟨k, fun h0 => ?_, hP.mem_of_pow_mem _ hk⟩
  rw [h0, pow_zero] at hk
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 hk)

theorem dvd_prod_pow {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (b : Fin n → ℕ) {k : Fin n} (hk : b k ≠ 0) :
    z k ∣ ∏ l, z l ^ b l :=
  (dvd_pow_self (z k) hk).trans (Finset.dvd_prod_of_mem (fun l => z l ^ b l) (Finset.mem_univ k))

theorem span_prod_pow_le_span {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) (b : Fin n → ℕ) {k : Fin n} (hk : b k ≠ 0) :
    Ideal.span {∏ l, z l ^ b l} ≤ Ideal.span {z k} :=
  Ideal.span_singleton_le_span_singleton.2 (dvd_prod_pow z b hk)

theorem ne_top_iff_le_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S] (J : Ideal S) : J ≠ ⊤ ↔ J ≤ maximalIdeal S :=
  ⟨IsLocalRing.le_maximalIdeal, fun h ht => (maximalIdeal.isMaximal S).ne_top (top_le_iff.1 (ht ▸ h))⟩

theorem generalizationPrime_isPrime {X : Scheme.{u}} {x y : X} (h : y ⤳ x) : (generalizationPrime h).IsPrime :=
  Ideal.comap_isPrime _ _

theorem mem_support_iff_stalkIdeal_le_generalizationPrime (hI : StalkIdealGeneralizationEqMap.{u}) (hS : MemSupportIffStalkIdealNeTop.{u}) {X : Scheme.{u}} (I : X.IdealSheafData) {y x : X}
    (h : y ⤳ x) : y ∈ I.support ↔ stalkIdeal I x ≤ generalizationPrime h := by
  rw [hS X I y, hI X I y x h, ne_top_iff_le_maximalIdeal]
  exact Ideal.map_le_iff_le_comap

theorem specializes_iff_generalizationPrime_le {X : Scheme.{u}} {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x) : y ⤳ y' ↔ generalizationPrime h ≤ generalizationPrime h' := by
  have hK := stalk_generalization_correspondence.{u}
  let T : Closeds X := ⟨closure {y}, isClosed_closure⟩
  have e := hK.2.1 X T y x isGenericPoint_closure h
  rw [← e, ← hK.1 X T x y' h']
  exact specializes_iff_mem_closure

theorem mem_stalkIdeal_vanishingIdeal_iff (hV : MemStalkVanishingIdealIff.{u}) {X : Scheme.{u}} (T : Closeds X) (x : X) (f : X.presheaf.stalk x) :
    f ∈ stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x ↔ ∀ (t : X) (h : t ⤳ x), t ∈ T → f ∈ generalizationPrime h :=
  hV X T x f

theorem exists_maximal_points_of_isClosed (X : Scheme.{u}) [IsNoetherian X] (T : Set X) (hT : IsClosed T) :
    ∃ (q : ℕ) (e : Fin q → X), Function.Injective e ∧ (∀ j, e j ∈ T ∧ ∀ y ∈ T, y ⤳ e j → y = e j) ∧
      ∀ x ∈ T, ∃ j, e j ⤳ x := by
  obtain ⟨𝒯, hTf, hTc, hTi, hBT⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  let g : 𝒯 → X := fun t => (hTi t.1 t.2).genericPoint
  have hgsp : ∀ (t : 𝒯) {x : X}, x ∈ t.1 → g t ⤳ x := fun t x hx =>
    (hTi t.1 t.2).isGenericPoint_genericPoint_closure.specializes (subset_closure hx)
  have hgt : ∀ t : 𝒯, g t ∈ t.1 := fun t => by
    have := (hTi t.1 t.2).isGenericPoint_genericPoint_closure.mem
    rwa [(hTc t.1 t.2).closure_eq] at this
  have hgT : ∀ t : 𝒯, g t ∈ T := fun t => by rw [hBT]; exact ⟨t.1, t.2, hgt t⟩
  let E : Set X := {η | η ∈ T ∧ ∀ y ∈ T, y ⤳ η → y = η}
  have : Finite 𝒯 := hTf.to_subtype
  have hEf : E.Finite := by
    refine (Set.finite_range g).subset ?_
    rintro η ⟨h1, h2⟩
    have h1' := h1
    rw [hBT] at h1'
    obtain ⟨t, ht, hη⟩ := h1'
    exact ⟨⟨t, ht⟩, h2 _ (hgT _) (hgsp ⟨t, ht⟩ hη)⟩
  have : Finite E := hEf.to_subtype
  obtain ⟨q, ⟨eqv⟩⟩ := Finite.exists_equiv_fin E
  refine ⟨q, fun j => (eqv.symm j).1, Subtype.val_injective.comp eqv.symm.injective, fun j => (eqv.symm j).2, ?_⟩
  intro x hx
  have hx' := hx
  rw [hBT] at hx'
  obtain ⟨t₀, ht₀, hxt₀⟩ := hx'
  obtain ⟨t, ⟨ht, hxt⟩, hmax⟩ := Set.Finite.exists_maximal (s := {t | t ∈ 𝒯 ∧ x ∈ t})
    (hTf.subset fun _ h => h.1) ⟨t₀, ht₀, hxt₀⟩
  have hE : g ⟨t, ht⟩ ∈ E := by
    refine ⟨hgT _, fun y hy hsp => ?_⟩
    rw [hBT] at hy
    obtain ⟨t', ht', hyt'⟩ := hy
    have hsub : t ⊆ t' := fun z hz => (hsp.trans (hgsp ⟨t, ht⟩ hz)).mem_closed (hTc t' ht') hyt'
    have hsub' : t' ⊆ t := hmax ⟨ht', hsub hxt⟩ hsub
    exact (hsp.antisymm (hgsp ⟨t, ht⟩ (hsub' hyt'))).eq
  refine ⟨eqv ⟨_, hE⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hgsp ⟨t, ht⟩ hxt

theorem isStrictNormalCrossingsFamilyAt_of_generalizationPrime {X : Scheme.{u}} {q : ℕ} (L : Fin q → Closeds X) (w : X)
    (hreg : IsRegularLocalRing (X.presheaf.stalk w)) (n : ℕ) (r : Fin n → X.presheaf.stalk w)
    (hr : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk w) n r) (Tag : Fin q → X → Prop)
    (hTag : ∀ i i' η, Tag i η → Tag i' η → i = i')
    (h : ∀ i, w ∈ L i → ∃ (η : X) (hη : η ⤳ w), Tag i η ∧
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L i)) w = generalizationPrime hη ∧
        ∃ j, generalizationPrime hη = Ideal.span {r j}) : IsStrictNormalCrossingsFamilyAt X L w := by
  have hK := stalk_generalization_correspondence.{u}
  choose η hη h1 h2 j h3 using fun i : {i : Fin q // w ∈ L i} => h i.1 i.2
  refine ⟨hreg, n, r, ⟨j, fun i i' hij => ?_⟩, hr, fun i => (h2 i).trans (h3 i)⟩
  have e : η i = η i' := hK.2.2.2.2 X w _ _ (hη i) (hη i') (by rw [h3, h3, hij])
  exact Subtype.ext (hTag _ _ (η i) (h1 i) (e ▸ h1 i'))

theorem exists_specializes_of_mem_closure_diff {X : Scheme.{u}} [IsNoetherian X] (A T : Set X) (hA : IsClosed A) (hT : IsClosed T) {w : X}
    (hw : w ∈ closure (A \ T)) : ∃ y, y ∈ A ∧ y ∉ T ∧ y ⤳ w := by
  classical
  obtain ⟨q, e, -, he, hcov⟩ := exists_maximal_points_of_isClosed X A hA
  let F : Set X := ⋃ l ∈ Finset.univ.filter (fun l => e l ∉ T), closure {e l}
  have hF : IsClosed F := isClosed_biUnion_finset fun l _ => isClosed_closure
  have hsub : A \ T ⊆ F := by
    rintro x ⟨hxA, hxT⟩
    obtain ⟨l, hl⟩ := hcov x hxA
    have hlT : e l ∉ T := fun hT' => hxT (hl.mem_closed hT hT')
    exact Set.mem_iUnion₂.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlT⟩, specializes_iff_mem_closure.1 hl⟩
  obtain ⟨l, hl, hwl⟩ := Set.mem_iUnion₂.1 (closure_minimal hsub hF hw)
  exact ⟨e l, (he l).1, (Finset.mem_filter.1 hl).2, specializes_iff_mem_closure.2 hwl⟩

end MaximalPointsOffSupport

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
