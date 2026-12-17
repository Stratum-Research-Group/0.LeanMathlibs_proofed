import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.ColonIdealSheaves

open Desingularization.FunctorialResolution.IntegralClosurePowers

theorem map_colon_of_isLocalization {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (K L : Ideal A) (hL : L.FG) :
    (K.colon (L : Set A)).map (algebraMap A B) =
      (K.map (algebraMap A B)).colon ((L.map (algebraMap A B) : Ideal B) : Set B) := by
  classical
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_colon]
    intro y hy
    rw [smul_eq_mul]
    obtain ⟨⟨⟨l, hl⟩, ⟨m, hm⟩⟩, hy'⟩ := (IsLocalization.mem_map_algebraMap_iff M B).1 hy
    have hu : IsUnit (algebraMap A B m) := IsLocalization.map_units B ⟨m, hm⟩
    have hxl : algebraMap A B x * y * algebraMap A B m ∈ K.map (algebraMap A B) := by
      rw [mul_assoc, hy', ← map_mul]
      have := (Submodule.mem_colon.1 hx) l hl
      rw [smul_eq_mul] at this
      exact Ideal.mem_map_of_mem _ this
    have := Ideal.mul_mem_right (↑hu.unit⁻¹ : B) _ hxl
    rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this
  · intro z hz
    rw [Submodule.mem_colon] at hz
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    dsimp only at hz ⊢
    obtain ⟨s, hs⟩ := hL
    have h1 : ∀ b ∈ s, ∃ m' ∈ M, m' * (a * b) ∈ K := by
      intro b hb
      have hbL : b ∈ L := hs ▸ Ideal.subset_span hb
      have hzb := hz (algebraMap A B b) (Ideal.mem_map_of_mem _ hbL)
      rw [smul_eq_mul] at hzb
      have hab : algebraMap A B (a * b) ∈ K.map (algebraMap A B) := by
        have e : algebraMap A B (a * b) =
            algebraMap A B m * (IsLocalization.mk' B a m * algebraMap A B b) := by
          rw [map_mul, ← IsLocalization.mk'_spec B a m]
          ring
        rw [e]
        exact Ideal.mul_mem_left _ _ hzb
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff M B K _).1 hab
    choose! f hfM hfK using h1
    have hw : (∏ b ∈ s, f b) ∈ M := prod_mem fun b hb => hfM b hb
    have hspan : L ≤ K.colon ({(∏ b ∈ s, f b) * a} : Set A) := by
      rw [← hs, Ideal.span_le]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_colon]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [smul_eq_mul]
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem f hx
      rw [hk]
      have := Ideal.mul_mem_left K k (hfK x hx)
      convert this using 1
      ring
    have hwa : a * (∏ b ∈ s, f b) ∈ K.colon (L : Set A) := by
      rw [Submodule.mem_colon]
      intro l hl
      have := (Submodule.mem_colon.1 (hspan hl)) _ rfl
      rw [smul_eq_mul] at this ⊢
      convert this using 1
      ring
    rw [← IsLocalization.mk'_cancel a m ⟨_, hw⟩, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hwa)

noncomputable def colonIdealSheaf {X : Scheme.{u}} [IsLocallyNoetherian X] (K L : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := (K.ideal U).colon (L.ideal U : Set Γ(X, U))
  map_ideal_basicOpen U f := by
    have e : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom = algebraMap _ _ := rfl
    have inst := U.2.isLocalization_basicOpen f
    have hK := K.map_ideal_basicOpen U f
    have hL := L.map_ideal_basicOpen U f
    rw [e] at hK hL
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    rw [e, map_colon_of_isLocalization (Submonoid.powers f) _ _ (IsNoetherian.noetherian _), hK, hL]
    rfl

theorem colonIdealSheaf_ideal {X : Scheme.{u}} [IsLocallyNoetherian X] (K L : X.IdealSheafData)
    (U : X.affineOpens) : (colonIdealSheaf K L).ideal U = (K.ideal U).colon (L.ideal U : Set Γ(X, U)) := rfl

theorem not_mem_integralClosure_span_mul {R : Type u} [CommRing R] {t : R} (ht : t ∈ nonZeroDivisors R) {C P : Ideal R}
    (hCP : C ≤ P) (hP : P ≠ ⊤) (h : t ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {t} * C)) : False := by
  classical
  obtain ⟨n, c, hc, heq⟩ := integral_of_mem_integralClosureSet _ _ h
  have hc' : ∀ i, ∃ d ∈ C ^ i, t ^ i * d = c i := by
    intro i
    have hi := hc i
    rw [mul_pow, Ideal.span_singleton_pow] at hi
    exact Ideal.mem_span_singleton_mul.1 hi
  choose d hd hdc using hc'
  have key : t ^ n * (1 + ∑ i ∈ Finset.range n, d (n - i)) = 0 := by
    rw [← heq, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hdc]
    have hin : i ≤ n := (Finset.mem_range.1 hi).le
    have e : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hin]
    rw [e]
    ring
  have h1 : 1 + ∑ i ∈ Finset.range n, d (n - i) = 0 :=
    (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem ht n)).1 key
  have hsum : ∑ i ∈ Finset.range n, d (n - i) ∈ P := by
    refine Ideal.sum_mem _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    exact hCP (Ideal.pow_le_self (by omega) (hd _))
  apply hP
  rw [Ideal.eq_top_iff_one]
  rw [eq_neg_of_add_eq_zero_left h1]
  exact P.neg_mem hsum

end Desingularization.FunctorialResolution.ColonIdealSheaves
