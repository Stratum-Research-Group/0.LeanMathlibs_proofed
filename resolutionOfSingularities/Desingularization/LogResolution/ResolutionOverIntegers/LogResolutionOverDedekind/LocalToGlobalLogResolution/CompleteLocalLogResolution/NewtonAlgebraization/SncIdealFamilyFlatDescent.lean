import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace SncFlatDescent

variable {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']

theorem comap_map_eq_of_flat (φ : O →+* O') [IsLocalHom φ] (hf : φ.Flat) (I : Ideal O) : (I.map φ).comap φ = I := by
  letI := φ.toAlgebra
  haveI : Module.Flat O O' := hf
  haveI : IsLocalHom (algebraMap O O') := ‹IsLocalHom φ›
  haveI : Module.FaithfullyFlat O O' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

theorem inj (φ : O →+* O') [IsLocalHom φ] (hf : φ.Flat) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : a ∈ ((⊥ : Ideal O).map φ).comap φ := by
    rw [Ideal.map_bot, Ideal.mem_comap, ha]; exact Ideal.zero_mem _
  rw [comap_map_eq_of_flat φ hf] at h
  simpa using h

theorem map_mem_nonZeroDivisors_of_flat (φ : O →+* O') (hf : φ.Flat) {f : O} (h : f ∈ nonZeroDivisors O) : φ f ∈ nonZeroDivisors O' := by
  letI := φ.toAlgebra
  haveI : Module.Flat O O' := hf
  have hr : IsSMulRegular O' f := Module.Flat.isSMulRegular_of_nonZeroDivisors h
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply hr
  change φ f * x = φ f * 0
  rw [mul_zero, mul_comm, hx]

theorem eq_of_map_eq_of_flat (φ : O →+* O') [IsLocalHom φ] (hf : φ.Flat) {I J : Ideal O} (h : I.map φ = J.map φ) : I = J := by
  rw [← comap_map_eq_of_flat φ hf I, h, comap_map_eq_of_flat φ hf J]

theorem map_span_singleton (φ : O →+* O') (x : O) : (Ideal.span {x}).map φ = Ideal.span {φ x} := by
  rw [Ideal.map_span, Set.image_singleton]

theorem isInvertibleIdeal_of_map_eq_span_nonZeroDivisor (φ : O →+* O') [IsLocalHom φ] (hf : φ.Flat) (I : Ideal O) (g : O') (hg : g ∈ nonZeroDivisors O')
    (hI : I.map φ = Ideal.span {g}) : IsInvertibleIdeal O I := by
  have hgI : g ∈ I.map φ := by rw [hI]; exact Ideal.subset_span rfl
  rw [Ideal.map, Submodule.mem_span_set'] at hgI
  obtain ⟨n, c, t, hsum⟩ := hgI
  have ht : ∀ i, ∃ d : O', (t i : O') = d * g := by
    intro i
    obtain ⟨s, hs, hst⟩ := (t i).2
    have : (t i : O') ∈ Ideal.span {g} := by rw [← hI, ← hst]; exact Ideal.mem_map_of_mem φ hs
    exact (Ideal.mem_span_singleton'.mp this).imp fun d hd => hd.symm
  choose d hd using ht
  have h1 : ∑ i, c i * d i = 1 := by
    have : (1 - ∑ i, c i * d i) * g = 0 := by
      rw [sub_mul, one_mul, Finset.sum_mul]
      conv_lhs => arg 1; rw [← hsum]
      simp only [smul_eq_mul, hd, mul_assoc, sub_self]
    have := (mem_nonZeroDivisors_iff_right.mp hg) _ this
    exact (sub_eq_zero.mp this).symm
  have hex : ∃ i, IsUnit (d i) := by
    by_contra hno
    push_neg at hno
    have : ∑ i, c i * d i ∈ maximalIdeal O' :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).mpr (hno i))
    rw [h1] at this
    exact (maximalIdeal.isMaximal O').ne_top ((Ideal.eq_top_iff_one _).mpr this)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨s, hs, hst⟩ := (t i).2
  have hsg : φ s = d i * g := by rw [hst]; exact hd i
  have hspan : (Ideal.span {s}).map φ = I.map φ := by
    rw [map_span_singleton, hI, hsg, Ideal.span_singleton_mul_left_unit hi]
  refine ⟨s, ?_, (eq_of_map_eq_of_flat φ hf hspan).symm⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  have hphi : φ a * φ s = 0 := by rw [← map_mul, ha, map_zero]
  rw [hsg, ← mul_assoc] at hphi
  have h2 := (mem_nonZeroDivisors_iff_right.mp hg) _ hphi
  have h3 : φ a = 0 := by
    rcases hi with ⟨u, hu⟩
    have : φ a * d i * ↑u⁻¹ = 0 := by rw [h2, zero_mul]
    rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at this
  exact inj φ hf (by rw [h3, map_zero])

end SncFlatDescent

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncFlatDescent in
theorem isInvertibleIdealMapIffOfFlat : IsInvertibleIdealMapIffOfFlat := by
  intro O O' _ _ _ _ _ _ φ _ hf I
  constructor
  · rintro ⟨f, hf0, rfl⟩
    exact ⟨φ f, map_mem_nonZeroDivisors_of_flat φ hf hf0, map_span_singleton φ f⟩
  · rintro ⟨g, hg, hI⟩
    exact isInvertibleIdeal_of_map_eq_span_nonZeroDivisor φ hf I g hg hI

namespace SncFlatDescent

variable {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']

theorem isSMulRegular_of_mem_nonZeroDivisors {R : Type u} [CommRing R] {r : R} (h : r ∈ nonZeroDivisors R) : IsSMulRegular R r := by
  intro a b hab
  change r * a = r * b at hab
  have : (a - b) * r = 0 := by rw [sub_mul, mul_comm a, mul_comm b, hab, sub_self]
  exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp h _ this)

theorem isUnit_one_sub_of_mem_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R) : IsUnit (1 - x) :=
  isUnit_one_sub_self_of_mem_nonunits x hx

theorem ncard_range_le {R : Type u} {n : ℕ} (z : Fin n → R) : (Set.range z).ncard ≤ n := by
  calc (Set.range z).ncard ≤ (Set.univ : Set (Fin n)).ncard := by rw [← Set.image_univ]; exact Set.ncard_image_le
    _ = n := by simp

theorem isRegularLocalRing_of_isRegularParameterSystem {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {z : Fin n → R}
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n z) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hz.2, ← hz.1]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range z)
  have h2 := ncard_range_le z
  exact_mod_cast h1.trans h2

theorem ne_zero_of_isRegularParameterSystem {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing R] {n : ℕ}
    {z : Fin n → R} (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n z) (k : Fin n) : z k ≠ 0 := by
  intro h0
  have hfin : (Set.range z).Finite := Set.finite_range z
  have hmem : (0 : R) ∈ Set.range z := ⟨k, h0⟩
  have h1 : (Set.range z \ {0}).ncard < n :=
    lt_of_lt_of_le (Set.ncard_sdiff_singleton_lt_of_mem hmem hfin) (ncard_range_le z)
  have h2 : (maximalIdeal R).spanFinrank ≤ (Set.range z \ {0}).ncard := by
    rw [← hz.1]
    change (Submodule.span R (Set.range z)).spanFinrank ≤ _
    rw [← Submodule.span_sdiff_singleton_zero]
    exact Submodule.spanFinrank_span_le_ncard_of_finite (hfin.diff)
  have h3 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    rw [(isRegularLocalRing_iff R).mp inferInstance, hz.2]
  have h4 : (maximalIdeal R).spanFinrank = n := by exact_mod_cast h3
  omega

theorem prod_pow_ne_zero_of_isRegularParameterSystem {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing R] {n : ℕ}
    {z : Fin n → R} (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n z) (e : Fin n → ℕ) : ∏ k, z k ^ e k ≠ 0 := by
  haveI : IsDomain R := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain R
  exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ne_zero_of_isRegularParameterSystem hz k)

theorem map_maximalIdeal_eq_of_dense_mod_pow (φ : O →+* O') [IsLocalHom φ] (π : O) (hπ : π ∈ maximalIdeal O)
    (hd : ∀ (N : ℕ) (x : O'), ∃ a : O, x - φ a ∈ Ideal.span {φ π ^ N}) : (maximalIdeal O).map φ = maximalIdeal O' := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun a ha => map_nonunit φ a ha
  · intro x hx
    obtain ⟨a, ha⟩ := hd 1 x
    rw [pow_one] at ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    have hπ' : φ π ∈ (maximalIdeal O).map φ := Ideal.mem_map_of_mem φ hπ
    have ham : a ∈ maximalIdeal O := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have : φ a ∈ maximalIdeal O' := by
        have e : φ a = x - c * φ π := by rw [hc]; ring
        rw [e]; exact Ideal.sub_mem _ hx (Ideal.mul_mem_left _ _ (map_nonunit φ π hπ))
      exact (mem_maximalIdeal _).mp this (hu.map φ)
    have e : x = φ a + c * φ π := by rw [hc]; ring
    rw [e]; exact Ideal.add_mem _ (Ideal.mem_map_of_mem φ ham) (Ideal.mul_mem_left _ _ hπ')

theorem ringKrullDim_eq_of_flat_of_dense_mod_pow (φ : O →+* O') [IsLocalHom φ] [IsNoetherianRing O] [IsNoetherianRing O'] (hf : φ.Flat) (π : O)
    (hπ : π ∈ maximalIdeal O) (hd : ∀ (N : ℕ) (x : O'), ∃ a : O, x - φ a ∈ Ideal.span {φ π ^ N})
    (hreg : π ∈ nonZeroDivisors O) : ringKrullDim O = ringKrullDim O' := by
  have hcomap : (Ideal.span {φ π}).comap φ = Ideal.span {π} := by rw [← map_span_singleton, comap_map_eq_of_flat φ hf]
  have hq : Function.Bijective (Ideal.quotientMap (Ideal.span {φ π}) φ hcomap.ge) := by
    refine ⟨Ideal.quotientMap_injective' hcomap.le, ?_⟩
    intro w
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨a, ha⟩ := hd 1 x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    rw [pow_one] at ha
    have := (Ideal.neg_mem_iff (I := Ideal.span {φ π})).mpr ha
    rwa [neg_sub] at this
  have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson (isSMulRegular_of_mem_nonZeroDivisors hreg)
    (by rw [ringJacobson_eq_maximalIdeal]; exact hπ)
  have h2 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson (isSMulRegular_of_mem_nonZeroDivisors (map_mem_nonZeroDivisors_of_flat φ hf hreg))
    (by rw [ringJacobson_eq_maximalIdeal]; exact map_nonunit φ π hπ)
  rw [← h1, ← h2, ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ hq)]

end SncFlatDescent

namespace SncFlatDescent

variable {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']

theorem map_span_prod_pow (φ : O →+* O') {n : ℕ} (z : Fin n → O) (e : Fin n → ℕ) :
    (Ideal.span {∏ k, z k ^ e k}).map φ = Ideal.span {∏ k, φ (z k) ^ e k} := by
  rw [map_span_singleton, map_prod]; simp only [map_pow]

theorem isSncIdealFamily_map_of_flat (φ : O →+* O') [IsLocalHom φ] [IsNoetherianRing O] [IsNoetherianRing O'] (hf : φ.Flat) (π : O)
    (hπ : π ∈ maximalIdeal O) (hd : ∀ (N : ℕ) (x : O'), ∃ a : O, x - φ a ∈ Ideal.span {φ π ^ N}) (ι : Type)
    (H : ι → Ideal O) (h : IsSncIdealFamily O (Ideal.span {π}) H) : IsSncIdealFamily O' (Ideal.span {φ π}) (fun j => (H j).map φ) := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, c1, c2, c3⟩ := h
  haveI := hreg
  have hπ0 : π ≠ 0 := by
    intro h0
    apply prod_pow_ne_zero_of_isRegularParameterSystem hz b
    rw [← Ideal.span_singleton_eq_bot, ← hP, h0, Ideal.span_singleton_eq_bot]
  haveI : IsDomain O := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain O
  have hdim := ringKrullDim_eq_of_flat_of_dense_mod_pow φ hf π hπ hd (mem_nonZeroDivisors_of_ne_zero hπ0)
  have hz' : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O' n (fun k => φ (z k)) := by
    refine ⟨?_, ?_⟩
    · rw [← map_maximalIdeal_eq_of_dense_mod_pow φ π hπ hd, ← hz.1, Ideal.map_span, ← Set.range_comp]; rfl
    · rw [hz.2, hdim]
  refine ⟨isRegularLocalRing_of_isRegularParameterSystem hz', n, fun k => φ (z k), b, a, hz', ?_, ?_, c1, c2, c3⟩
  · rw [← map_span_singleton φ π, hP, map_span_prod_pow]
  · intro j; beta_reduce; rw [hH j, map_span_prod_pow]

theorem isSncIdealFamily_of_isSncIdealFamily_map_of_flat (hI : IsInvertibleIdealMapIffOfFlat.{u}) (φ : O →+* O') [IsLocalHom φ] [IsNoetherianRing O] [IsNoetherianRing O'] (hf : φ.Flat)
    (π : O) (hπ : π ∈ maximalIdeal O) (hd : ∀ (N : ℕ) (x : O'), ∃ a : O, x - φ a ∈ Ideal.span {φ π ^ N}) (ι : Type)
    (H : ι → Ideal O) (h : IsSncIdealFamily O' (Ideal.span {φ π}) (fun j => (H j).map φ)) : IsSncIdealFamily O (Ideal.span {π}) H := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, c1, c2, c3⟩ := h
  haveI := hreg
  haveI : IsDomain O' := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain O'
  haveI : IsDomain O := Function.Injective.isDomain φ (inj φ hf)
  have hPa : Associated (φ π) (∏ k, z k ^ b k) := Ideal.span_singleton_eq_span_singleton.mp hP
  have hπ0 : π ≠ 0 := by
    intro h0
    apply prod_pow_ne_zero_of_isRegularParameterSystem hz b
    rw [← hPa.eq_zero_iff, h0, map_zero]
  have hπm' : φ π ∈ maximalIdeal O' := map_nonunit φ π hπ
  have hzm : ∀ k, z k ∈ maximalIdeal O' := fun k => hz.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hsq : Ideal.span {φ π ^ 2} ≤ maximalIdeal O' ^ 2 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hπm' 2)
  choose y hy using fun k => hd 2 (z k)
  have hvert : ∀ k, b k ≠ 0 → Associated (φ (y k)) (z k) := by
    intro k hk
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hy k)
    have hdvd : z k ∣ φ π :=
      hPa.dvd_iff_dvd_right.mpr ((dvd_pow_self _ hk).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)))
    obtain ⟨w, hw⟩ := hdvd
    have hu := isUnit_one_sub_of_mem_maximalIdeal (Ideal.mul_mem_left (maximalIdeal O') (c * w) hπm')
    have e : φ (y k) = z k * (1 - c * w * φ π) := by linear_combination hc - c * φ π * hw
    exact Associated.symm ⟨hu.unit, by rw [IsUnit.unit_spec, ← e]⟩
  have hinv : ∀ j, IsInvertibleIdeal O (H j) := fun j =>
    (hI O O' φ hf (H j)).mpr ⟨_, mem_nonZeroDivisors_of_ne_zero (prod_pow_ne_zero_of_isRegularParameterSystem hz (a j)), hH j⟩
  have hhor : ∀ j k, b k = 0 → a j k ≠ 0 → ∃ g : O, Associated (φ g) (z k) := by
    intro j k hb hak
    obtain ⟨f, -, hfj⟩ := hinv j
    have hfa : Associated (φ f) (∏ l, z l ^ a j l) := by
      apply Ideal.span_singleton_eq_span_singleton.mp
      rw [← map_span_singleton, ← hfj]; exact hH j
    have hVa : Associated (φ (∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), y l ^ a j l))
        (∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), z l ^ a j l) := by
      simp only [map_prod, map_pow]
      exact Associated.prod _ _ _ fun l hl => (hvert l (Finset.mem_filter.mp hl).2).pow_pow
    have hsplit : ∏ l, z l ^ a j l = (∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), z l ^ a j l) * z k := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l => b l ≠ 0)]
      congr 1
      rw [Finset.prod_eq_single_of_mem k (by simp [hb])]
      · rw [show a j k = 1 by have := c1 j k hb; omega, pow_one]
      · intro l hl hlk
        have hbl : b l = 0 := not_not.mp (Finset.mem_filter.mp hl).2
        have : a j l = 0 := by
          by_contra hne
          exact hlk (c2 j l k hbl hb hne hak)
        rw [this, pow_zero]
    have hW0 : (∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), z l ^ a j l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (ne_zero_of_isRegularParameterSystem hz l)
    have hdvd : φ (∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), y l ^ a j l) ∣ φ f := by
      rw [hVa.dvd_iff_dvd_left, hfa.dvd_iff_dvd_right, hsplit]; exact dvd_mul_right _ _
    have hfV : f ∈ Ideal.span {∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), y l ^ a j l} := by
      rw [← comap_map_eq_of_flat φ hf (Ideal.span _), Ideal.mem_comap, map_span_singleton]
      exact Ideal.mem_span_singleton.mpr hdvd
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hfV
    refine ⟨g, ?_⟩
    have h1 : Associated (φ (∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), y l ^ a j l) * φ g)
        ((∏ l ∈ Finset.univ.filter (fun l => b l ≠ 0), z l ^ a j l) * z k) := by
      rw [← map_mul, ← hg, ← hsplit]; exact hfa
    exact h1.of_mul_left hVa (hVa.ne_zero_iff.mpr hW0)
  have hx : ∀ k, ∃ x : O, ((b k ≠ 0 ∨ ∃ j, a j k ≠ 0) → Associated (φ x) (z k)) ∧ φ x ∈ maximalIdeal O' ∧
      z k ∈ Ideal.span {φ x} ⊔ maximalIdeal O' ^ 2 := by
    intro k
    have hcase : ∀ x : O, Associated (φ x) (z k) → ((b k ≠ 0 ∨ ∃ j, a j k ≠ 0) → Associated (φ x) (z k)) ∧
        φ x ∈ maximalIdeal O' ∧ z k ∈ Ideal.span {φ x} ⊔ maximalIdeal O' ^ 2 := by
      intro x hx
      refine ⟨fun _ => hx, ?_, ?_⟩
      · obtain ⟨u, hu⟩ := hx.symm; rw [← hu]; exact Ideal.mul_mem_right _ _ (hzm k)
      · obtain ⟨u, hu⟩ := hx; apply Ideal.mem_sup_left; rw [← hu]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    by_cases h1 : b k ≠ 0
    · exact ⟨y k, hcase _ (hvert k h1)⟩
    by_cases h2 : ∃ j, a j k ≠ 0
    · obtain ⟨j, hj⟩ := h2
      obtain ⟨g, hg⟩ := hhor j k (not_not.mp h1) hj
      exact ⟨g, hcase g hg⟩
    · refine ⟨y k, fun h => (h.elim h1 h2).elim, ?_, ?_⟩
      · have e : φ (y k) = z k - (z k - φ (y k)) := by ring
        rw [e]; exact Ideal.sub_mem _ (hzm k) (Ideal.pow_le_self two_ne_zero (hsq (hy k)))
      · have e : z k = φ (y k) + (z k - φ (y k)) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) (Ideal.mem_sup_right (hsq (hy k)))
  choose x hxA hxm hxs using hx
  have hJ : Ideal.span (Set.range fun k => φ (x k)) = maximalIdeal O' := by
    apply le_antisymm
    · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
    · have hfg : (maximalIdeal O').FG := IsNoetherian.noetherian _
      refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
      rw [Ideal.smul_eq_mul, ← sq]
      conv_lhs => rw [← hz.1]
      rw [Ideal.span_le, Set.range_subset_iff]
      intro k
      have hle : Ideal.span {φ (x k)} ≤ Ideal.span (Set.range fun k => φ (x k)) :=
        Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨k, rfl⟩)
      exact sup_le_sup_right hle _ (hxs k)
  have hK : Ideal.span (Set.range x) = maximalIdeal O := by
    apply le_antisymm
    · refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun k => ?_)
      exact (mem_maximalIdeal _).mpr fun hu => (mem_maximalIdeal _).mp (hxm k) (hu.map φ)
    · have hmap : (Ideal.span (Set.range x)).map φ = maximalIdeal O' := by
        rw [Ideal.map_span, ← Set.range_comp]; exact hJ
      rw [← comap_map_eq_of_flat φ hf (Ideal.span (Set.range x)), hmap]
      exact Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_eq_of_dense_mod_pow φ π hπ hd).le
  have hdim := ringKrullDim_eq_of_flat_of_dense_mod_pow φ hf π hπ hd (mem_nonZeroDivisors_of_ne_zero hπ0)
  have hx' : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n x := ⟨hK, by rw [hz.2, hdim]⟩
  have hassoc : ∀ e : Fin n → ℕ, (∀ k, e k ≠ 0 → (b k ≠ 0 ∨ ∃ j, a j k ≠ 0)) →
      (Ideal.span {∏ k, x k ^ e k}).map φ = Ideal.span {∏ k, z k ^ e k} := by
    intro e he
    rw [map_span_prod_pow]
    apply Ideal.span_singleton_eq_span_singleton.mpr
    refine Associated.prod _ _ _ fun k _ => ?_
    by_cases hk : e k = 0
    · rw [hk, pow_zero, pow_zero]
      exact Associated.refl _
    · exact (hxA k (he k hk)).pow_pow
  refine ⟨isRegularLocalRing_of_isRegularParameterSystem hx', n, x, b, a, hx', ?_, ?_, c1, c2, c3⟩
  · apply eq_of_map_eq_of_flat φ hf
    rw [map_span_singleton φ π, hassoc b (fun k hk => Or.inl hk)]; exact hP
  · intro j
    apply eq_of_map_eq_of_flat φ hf
    rw [hassoc (a j) (fun k hk => Or.inr ⟨j, hk⟩)]; exact hH j

end SncFlatDescent

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncFlatDescent in
theorem isSncIdealFamilyMapIffOfFlat_of_invertible (hI : IsInvertibleIdealMapIffOfFlat.{u}) : IsSncIdealFamilyMapIffOfFlat.{u} := by
  intro O O' _ _ _ _ _ _ φ _ hf π hπ hd ι H
  exact ⟨isSncIdealFamily_map_of_flat φ hf π hπ hd ι H, isSncIdealFamily_of_isSncIdealFamily_map_of_flat hI φ hf π hπ hd ι H⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
