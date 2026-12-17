import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.ClosureOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.LogSncCriterion
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

namespace GeneralizationPrimeSnc

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization

theorem exists_mem_dvd_mem_of_dvd_multiset_prod {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) (hP : P.IsPrime) (s : Multiset R) :
    (∀ q ∈ s, Prime q) → ∀ g : R, g ∣ s.prod → g ∈ P → ∃ q ∈ s, q ∣ g ∧ q ∈ P := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ g hg hgP
    rw [Multiset.prod_zero] at hg
    exact absurd (P.eq_top_of_isUnit_mem hgP (isUnit_of_dvd_one hg)) hP.ne_top
  | cons a s ih =>
    intro hs g hg hgP
    rw [Multiset.prod_cons] at hg
    have ha : Prime a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ q ∈ s, Prime q := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
    rcases ha.left_dvd_or_dvd_right_of_dvd_mul hg with h | h
    · obtain ⟨g', rfl⟩ := h
      rcases hP.mem_or_mem hgP with h1 | h1
      · exact ⟨a, Multiset.mem_cons_self a s, dvd_mul_right a g', h1⟩
      · obtain ⟨q, hq, h2, h3⟩ := ih hs' g' ((mul_dvd_mul_iff_left ha.ne_zero).mp hg) h1
        exact ⟨q, Multiset.mem_cons_of_mem hq, h2.mul_left a, h3⟩
    · obtain ⟨q, hq, h2, h3⟩ := ih hs' g h hgP
      exact ⟨q, Multiset.mem_cons_of_mem hq, h2, h3⟩

theorem exists_dvd_mem_of_dvd_finset_prod_pow {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) (hP : P.IsPrime) {n : ℕ}
    (r : Fin n → R) (hr : ∀ j, Prime (r j)) (J : Finset (Fin n)) (N : ℕ) (g : R) (hg : g ∣ (∏ j ∈ J, r j) ^ N)
    (hgP : g ∈ P) : ∃ j, r j ∣ g ∧ r j ∈ P := by
  obtain ⟨q, hq, h1, h2⟩ := exists_mem_dvd_mem_of_dvd_multiset_prod P hP (N • J.1.map r) (fun q hq => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hq)
    exact hr j) g (by rw [Multiset.prod_nsmul]; exact hg) hgP
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hq)
  exact ⟨j, h1, h2⟩

theorem exists_finite_generic_points_of_isClosed (X : Scheme.{u}) [IsNoetherian X] (T : Set X) (hT : IsClosed T) :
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
  haveI : Finite 𝒯 := hTf.to_subtype
  have hEf : E.Finite := by
    refine (Set.finite_range g).subset ?_
    rintro η ⟨h1, h2⟩
    have h1' := h1
    rw [hBT] at h1'
    obtain ⟨t, ht, hη⟩ := h1'
    exact ⟨⟨t, ht⟩, h2 _ (hgT _) (hgsp ⟨t, ht⟩ hη)⟩
  haveI : Finite E := hEf.to_subtype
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

theorem isStrictNormalCrossingsFamilyAt_of_generalizationPrime (hK : StalkGeneralizationCorrespondence.{u}) {X : Scheme.{u}} {q : ℕ} (L : Fin q → Closeds X) (w : X)
    (hreg : IsRegularLocalRing (X.presheaf.stalk w)) (n : ℕ) (r : Fin n → X.presheaf.stalk w)
    (hr : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk w) n r) (Tag : Fin q → X → Prop)
    (hTag : ∀ i i' η, Tag i η → Tag i' η → i = i')
    (h : ∀ i, w ∈ L i → ∃ (η : X) (hη : η ⤳ w), Tag i η ∧
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L i)) w = generalizationPrime hη ∧
        ∃ j, generalizationPrime hη = Ideal.span {r j}) : IsStrictNormalCrossingsFamilyAt X L w := by
  choose η hη h1 h2 j h3 using fun i : {i : Fin q // w ∈ L i} => h i.1 i.2
  refine ⟨hreg, n, r, ⟨j, fun i i' hij => ?_⟩, hr, fun i => (h2 i).trans (h3 i)⟩
  have e : η i = η i' := hK.2.2.2.2 X w _ _ (hη i) (hη i') (by rw [h3, h3, hij])
  exact Subtype.ext (hTag _ _ (η i) (h1 i) (e ▸ h1 i'))

theorem mem_of_isDVRSubalgebra_of_le_of_not_le {k K : Type u} [CommRing k] [Field K] [Algebra k K] {O O' : Subalgebra k K}
    (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) (hle : O ≤ O') (hne : ¬ O' ≤ O) (w : K) : w ∈ O' := by
  obtain ⟨hv, hn, -⟩ := hO
  obtain ⟨z, hz', hz⟩ := SetLike.not_le_iff_exists.1 hne
  have hzi : z⁻¹ ∈ O := (hv z).resolve_left hz
  have hz0 : z ≠ 0 := by rintro rfl; exact hz O.zero_mem
  by_contra hw
  have hw0 : w ≠ 0 := by rintro rfl; exact hw O'.zero_mem
  have h1 : ∀ n : ℕ, z ^ n * w⁻¹ ∈ O := by
    intro n
    rcases hv (z ^ n * w⁻¹) with h | h
    · exact h
    · exfalso
      apply hw
      have : w = z ^ n * (z ^ n * w⁻¹)⁻¹ := by field_simp
      rw [this]
      exact O'.mul_mem (O'.pow_mem hz' n) (hle h)
  let f : ℕ →o Submodule O O :=
    ⟨fun n => Ideal.span {(⟨z ^ n * w⁻¹, h1 n⟩ : O)}, monotone_nat_of_le_succ fun n => by
      refine (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨⟨z⁻¹, hzi⟩, Subtype.ext ?_⟩)
      show z⁻¹ * (z ^ (n + 1) * w⁻¹) = z ^ n * w⁻¹
      field_simp; ring⟩
  obtain ⟨n, hn'⟩ := monotone_stabilizes_iff_noetherian.2 hn f
  have h2 : (⟨z ^ (n + 1) * w⁻¹, h1 (n + 1)⟩ : O) ∈ Ideal.span {(⟨z ^ n * w⁻¹, h1 n⟩ : O)} := by
    have e : Ideal.span {(⟨z ^ n * w⁻¹, h1 n⟩ : O)} = Ideal.span {(⟨z ^ (n + 1) * w⁻¹, h1 (n + 1)⟩ : O)} :=
      hn' (n + 1) (Nat.le_succ n)
    rw [e]; exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
  have hc' : (c : K) * (z ^ n * w⁻¹) = z ^ (n + 1) * w⁻¹ := congrArg Subtype.val hc
  have : (c : K) = z := by
    have hne0 : z ^ n * w⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hz0) (inv_ne_zero hw0)
    apply mul_right_cancel₀ hne0
    rw [hc']; ring
  exact hz (this ▸ c.2)

theorem generalizationPrime_le_iff (hK : StalkGeneralizationCorrespondence.{u}) {X : Scheme.{u}} {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x) :
    generalizationPrime h' ≤ generalizationPrime h ↔ y' ⤳ y := by
  obtain ⟨hMem, hGen, -, -, -⟩ := hK
  let T : Closeds X := ⟨closure {y'}, isClosed_closure⟩
  rw [← hGen X T y' x isGenericPoint_closure h', ← hMem X T x y h]
  exact specializes_iff_mem_closure.symm

theorem generalizationPrime_isPrime {X : Scheme.{u}} {x y : X} (h : y ⤳ x) : (generalizationPrime h).IsPrime :=
  Ideal.comap_isPrime _ _

end GeneralizationPrimeSnc

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
