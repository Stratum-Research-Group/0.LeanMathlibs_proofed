import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.MonomialGeneratorIdentities
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace AssociatedMonomialCofactor
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint

theorem exists_isUnit_prod_pow_eq_mul {R : Type*} [CommRing R] {n : ℕ} (t : Fin n → R) (β α : Fin n → ℕ)
    (h : ∀ l, β l ≠ α l → IsUnit (t l)) : ∃ w : R, IsUnit w ∧ ∏ l, t l ^ β l = (∏ l, t l ^ α l) * w := by
  classical
  have hl : ∀ l, ∃ w : R, IsUnit w ∧ t l ^ β l = t l ^ α l * w := by
    intro l
    by_cases hb : β l = α l
    · exact ⟨1, isUnit_one, by rw [hb, mul_one]⟩
    · obtain ⟨u, hu⟩ := h l hb
      refine ⟨((u⁻¹ ^ α l * u ^ β l : Rˣ) : R), Units.isUnit _, ?_⟩
      rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, one_mul]
  choose w hw hwt using hl
  exact ⟨∏ l, w l, IsUnit.prod_iff.2 fun l _ => hw l, by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun l _ => hwt l⟩

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

theorem one_mem_primeCoordinateIdeal_of_prod_pow_mem (C : StrictLogChart p n S) (l : Fin n) (γ : Fin n → ℕ) (hγ : γ l = 0)
    (h : (∏ m, C.coord m ^ γ m) ∈ PBasisCoefficients.primeCoordinateIdeal C {l}) : (1 : S) ∈ PBasisCoefficients.primeCoordinateIdeal C {l} := by
  have hreg : IsSMulRegular (S ⧸ PBasisCoefficients.primeCoordinateIdeal C {l}) (Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C {l}) (∏ m, C.coord m ^ γ m)) := by
    rw [map_prod]
    refine Finset.prod_induction _ (fun r => IsSMulRegular (S ⧸ PBasisCoefficients.primeCoordinateIdeal C {l}) r) (fun a b ha hb => ha.mul hb)
      (IsSMulRegular.one _) fun m _ => ?_
    rw [map_pow]
    by_cases hm : m = l
    · subst hm; rw [hγ, pow_zero]; exact IsSMulRegular.one _
    · exact (PBasisCoefficients.isSMulRegular_coord_quotient_primeCoordinateIdeal C {l} (i := m) (by simpa using hm)).pow _
  have h0 : Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C {l}) (∏ m, C.coord m ^ γ m) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h
  have h1 : Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C {l}) (1 : S) = Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C {l}) 0 := by
    apply hreg
    simp only [smul_eq_mul, map_one, map_zero, mul_one, mul_zero, h0]
  rw [Ideal.Quotient.eq, sub_zero] at h1
  exact h1

theorem prod_pow_not_mem_span_coord (C : StrictLogChart p n S) {A : Type u} [CommRing A] {X : A} (E : ChartOfAffine C A (Ideal.span {X}))
    (yA : Fin n → A) (hyA : ∀ l ∈ C.xs, E.ι (yA l) = Ideal.Quotient.mk _ (C.coord l))
    (hX : X = ∏ m, yA m ^ C.α m) {l : Fin n} (hl : l ∈ C.xs) (q : Ideal A) [hq : q.IsPrime] (hlq : yA l ∈ q)
    (γ : Fin n → ℕ) (hγl : γ l = 0) (hγ : ∀ m, γ m ≠ 0 → m ∈ C.xs) :
    (∏ m, yA m ^ γ m) ∉ Ideal.span {yA l} := by
  intro hmem
  obtain ⟨y0, hy0⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.mk_surjective (E.ι y0)
  have hιprod : E.ι (∏ m, yA m ^ γ m) = Ideal.Quotient.mk _ (∏ m, C.coord m ^ γ m) := by
    simp only [map_prod, map_pow]
    refine Finset.prod_congr rfl fun m _ => ?_
    by_cases h0 : γ m = 0
    · rw [h0, pow_zero, pow_zero]
    · rw [hyA m (hγ m h0)]
  have hαl : 1 ≤ C.α l := C.α_pos l hl
  have h1 : (∏ m, C.coord m ^ γ m) - σ * C.coord l ∈ Ideal.span {C.definingEquation p} := by
    rw [← Ideal.Quotient.eq, ← hιprod, ← hy0, map_mul E.ι, map_mul (Ideal.Quotient.mk _), hyA l hl, hσ]
  have htl : C.coord l ∈ Ideal.span (C.coord '' ((({l} : Finset (Fin n))) : Set (Fin n))) :=
    Ideal.subset_span (Set.mem_image_of_mem _ (by simp))
  have h2 : (∏ m, C.coord m ^ γ m) ∈ PBasisCoefficients.primeCoordinateIdeal C {l} := by
    rw [← PBasisCoefficients.span_definingEquation_sup_span_coord_eq C {l} ⟨l, Finset.mem_singleton_self l, hαl⟩]
    have e : (∏ m, C.coord m ^ γ m) = ((∏ m, C.coord m ^ γ m) - σ * C.coord l) + σ * C.coord l := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ htl))
  have h3 := one_mem_primeCoordinateIdeal_of_prod_pow_mem C l γ hγl h2
  rw [← PBasisCoefficients.span_definingEquation_sup_span_coord_eq C {l} ⟨l, Finset.mem_singleton_self l, hαl⟩] at h3
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h3
  rw [Finset.coe_singleton, Set.image_singleton] at hz
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  have hy0' : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) y = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hy
  obtain ⟨r, y1, hr⟩ := (E.modπ 1).1 d
  have e1 : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) d * Ideal.Quotient.mk _ (C.coord l) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) hyz
    rw [map_add, hy0', zero_add, map_mul, map_one] at this
    exact this
  have key : E.ι (1 - yA l * r) = Ideal.Quotient.mk _ (C.monomial ^ 1 * (y1 * C.coord l)) := by
    rw [show C.monomial ^ 1 * (y1 * C.coord l) = (C.monomial ^ 1 * y1) * C.coord l by ring, map_mul (Ideal.Quotient.mk _) (C.monomial ^ 1 * y1),
      map_sub, map_one, map_mul, hyA l hl]
    linear_combination (-1 : S ⧸ Ideal.span {C.definingEquation p}) * e1 + Ideal.Quotient.mk _ (C.coord l) * hr
  have hmemX := (E.modπ 1).2 _ ⟨_, key⟩
  rw [pow_one] at hmemX
  have hXq : X ∈ q := by
    have hd : yA l ∣ X := hX ▸ (dvd_pow_self _ (by omega)).trans
      (Finset.dvd_prod_of_mem (fun m => yA m ^ C.α m) (Finset.mem_univ l))
    obtain ⟨k, hk⟩ := hd
    rw [hk]; exact q.mul_mem_right _ hlq
  have h1q : (1 - yA l * r) ∈ q := (Ideal.span_singleton_le_iff_mem q).2 hXq hmemX
  have h1' : (1 : A) ∈ q := by
    have e : (1 : A) = (1 - yA l * r) + yA l * r := by ring
    rw [e]; exact q.add_mem h1q (q.mul_mem_right _ hlq)
  exact hq.ne_top ((Ideal.eq_top_iff_one _).2 h1')

theorem prod_pow_eq_pow_mul_prod_update {R : Type*} [CommMonoid R] {n : ℕ} (y : Fin n → R) (γ : Fin n → ℕ) (l : Fin n) :
    ∏ m, y m ^ γ m = y l ^ γ l * ∏ m, y m ^ Function.update γ l 0 m := by
  classical
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ l),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ l) (fun m => y m ^ Function.update γ l 0 m)]
  simp only [Function.update_self, pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have hml : m ≠ l := by simpa using hm
  rw [Function.update_of_ne hml]

theorem exponent_eq_of_associated_monomial (C : StrictLogChart p n S) {A : Type u} [CommRing A] [IsDomain A] {X : A} (E : ChartOfAffine C A (Ideal.span {X}))
    (yA : Fin n → A) (hyA : ∀ l ∈ C.xs, E.ι (yA l) = Ideal.Quotient.mk _ (C.coord l))
    (hX : X = ∏ m, yA m ^ C.α m) (hX0 : X ≠ 0) {l : Fin n} (hl : l ∈ C.xs) (q : Ideal A) [q.IsPrime]
    (hlq : yA l ∈ q) (β : Fin n → ℕ) (hβ : ∀ m, β m ≠ 0 → m ∈ C.xs) (r1 r2 : A)
    (e1 : ∏ m, yA m ^ β m = r1 * X) (e2 : X = r2 * ∏ m, yA m ^ β m) : β l = C.α l := by
  classical
  have hyl0 : yA l ≠ 0 := fun h0 => hX0 (by
    rw [hX]; exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0]; exact zero_pow (by have := C.α_pos l hl; omega)))
  have hupd : ∀ γ : Fin n → ℕ, (∀ m, γ m ≠ 0 → m ∈ C.xs) → ∀ m, Function.update γ l 0 m ≠ 0 → m ∈ C.xs := by
    intro γ hγ m hm
    by_cases hml : m = l
    · subst hml; simp at hm
    · rw [Function.update_of_ne hml] at hm; exact hγ m hm
  have hMα := prod_pow_not_mem_span_coord C E yA hyA hX hl q hlq (Function.update C.α l 0) (by simp)
    (hupd _ fun m hm => by by_contra hc; exact hm (C.α_zero m hc))
  have hMβ := prod_pow_not_mem_span_coord C E yA hyA hX hl q hlq (Function.update β l 0) (by simp) (hupd _ hβ)
  set Mα := ∏ m, yA m ^ Function.update C.α l 0 m
  set Mβ := ∏ m, yA m ^ Function.update β l 0 m
  have e1' : yA l ^ β l * Mβ = r1 * (yA l ^ C.α l * Mα) := by rw [← prod_pow_eq_pow_mul_prod_update, ← prod_pow_eq_pow_mul_prod_update, ← hX]; exact e1
  have e2' : yA l ^ C.α l * Mα = r2 * (yA l ^ β l * Mβ) := by rw [← prod_pow_eq_pow_mul_prod_update, ← prod_pow_eq_pow_mul_prod_update, ← hX]; exact e2
  rcases lt_trichotomy (β l) (C.α l) with h | h | h
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, C.α l = β l + k + 1 := ⟨C.α l - β l - 1, by omega⟩
    rw [hk] at e1'
    have h0 : yA l ^ β l * (Mβ - yA l * (r1 * yA l ^ k * Mα)) = 0 := by rw [mul_sub, e1']; ring
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact pow_ne_zero _ hyl0 h0
    · rw [sub_eq_zero] at h0
      exact hMβ (h0 ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  · exact h
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, β l = C.α l + k + 1 := ⟨β l - C.α l - 1, by omega⟩
    rw [hk] at e2'
    have h0 : yA l ^ C.α l * (Mα - yA l * (r2 * yA l ^ k * Mβ)) = 0 := by rw [mul_sub, e2']; ring
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact pow_ne_zero _ hyl0 h0
    · rw [sub_eq_zero] at h0
      exact hMα (h0 ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

end

end AssociatedMonomialCofactor
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
