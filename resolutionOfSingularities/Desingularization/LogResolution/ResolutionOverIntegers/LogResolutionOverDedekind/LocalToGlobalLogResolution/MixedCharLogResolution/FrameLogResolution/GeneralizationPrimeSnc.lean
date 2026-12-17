import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DominatingSncModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StalkGeneralizationCorrespondence
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

namespace DiscreteValuationPointsOffClosed

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem exists_prime_dvd_mem_of_dvd_prod {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) (hP : P.IsPrime) (s : Multiset R) :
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

theorem exists_prime_dvd_mem_of_dvd_prod_pow {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) (hP : P.IsPrime) {n : ℕ}
    (r : Fin n → R) (hr : ∀ j, Prime (r j)) (J : Finset (Fin n)) (N : ℕ) (g : R) (hg : g ∣ (∏ j ∈ J, r j) ^ N)
    (hgP : g ∈ P) : ∃ j, r j ∣ g ∧ r j ∈ P := by
  obtain ⟨q, hq, h1, h2⟩ := exists_prime_dvd_mem_of_dvd_prod P hP (N • J.1.map r) (fun q hq => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hq)
    exact hr j) g (by rw [Multiset.prod_nsmul]; exact hg) hgP
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hq)
  exact ⟨j, h1, h2⟩

theorem not_isUnitIn_of_mem_nonUnitsIn_of_isDVRSubalgebra {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hB : ChartAxioms k)
    {O O' : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) (hle : O ≤ O') {z t : K} (hz : z ∈ O) (hz0 : z ≠ 0)
    (hzu : ¬ IsUnitIn O' z) (ht : t ∈ nonUnitsIn O) : ¬ IsUnitIn O' t := by
  obtain ⟨hv, hn, -⟩ := hO
  haveI : PreValuationRing O := ⟨fun a b => by
    by_cases ha : (a : K) = 0
    · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
    by_cases hb : (b : K) = 0
    · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
    rcases hv ((b : K) / a) with h | h
    · exact ⟨⟨_, h⟩, Or.inl (Subtype.ext (by simp; field_simp))⟩
    · exact ⟨⟨_, h⟩, Or.inr (Subtype.ext (by simp; field_simp))⟩⟩
  haveI : ValuationRing O := {}
  haveI : IsPrincipalIdealRing O := IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout
  have hrad : (⟨t, ht.1⟩ : O) ∈ (Ideal.span {(⟨z, hz⟩ : O)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      have := hIQ (Ideal.subset_span rfl)
      exact hz0 (congrArg Subtype.val (Ideal.mem_bot.mp this))
    have hm : Q.IsMaximal := IsPrime.to_maximal_ideal hQ0
    rw [IsLocalRing.eq_maximalIdeal hm, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => ht.2 ((hB.isU_iff _).2 hu)
  obtain ⟨n, hn'⟩ := hrad
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn'
  have hc' : (c : K) * z = t ^ n := by simpa using congrArg Subtype.val hc
  intro hu
  apply hzu
  refine ⟨hle hz, hz0, ?_⟩
  have ht0 := hu.2.1
  have e : z⁻¹ = (c : K) * (t⁻¹) ^ n := by
    rw [inv_pow, ← hc']
    have hc0 : (c : K) ≠ 0 := by
      intro h; rw [h, zero_mul] at hc'; exact pow_ne_zero n ht0 hc'.symm
    field_simp
  rw [e]
  exact O'.mul_mem (hle c.2) (O'.pow_mem hu.2.2 n)

theorem exists_maximalPoints_of_isClosed (X : Scheme.{u}) [IsNoetherian X] (T : Set X) (hT : IsClosed T) :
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

theorem specializes_of_generalizationPrime_le (hK : StalkGeneralizationCorrespondence.{u}) {X : Scheme.{u}} {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x)
    (hle : generalizationPrime h ≤ generalizationPrime h') : y ⤳ y' := by
  let T : Closeds X := ⟨closure {y}, isClosed_closure⟩
  have e := hK.2.1 X T y x isGenericPoint_closure h
  have := (hK.1 X T x y' h').2 (by rw [e]; exact hle)
  exact specializes_iff_mem_closure.mpr this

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

end DiscreteValuationPointsOffClosed

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
