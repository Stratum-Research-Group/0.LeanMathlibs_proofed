import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftAtBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Mathlib.Logic.Equiv.Fin.Rotate
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AffineChartMonomials

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section
variable {R : Type*} [CommRing R] {q d : ℕ} (t : Fin d → R) (l : Fin d)

def cyclicShiftExponent : (Fin d → Fin (q + 1)) ≃ (Fin d → Fin (q + 1)) :=
  Equiv.piCongrRight fun j => if j = l then finRotate (q + 1) else Equiv.refl _

theorem cyclicShiftExponent_apply (α : Fin d → Fin (q + 1)) (j : Fin d) :
    cyclicShiftExponent l α j = if j = l then finRotate (q + 1) (α j) else α j := by
  simp only [cyclicShiftExponent, Equiv.piCongrRight_apply, Pi.map_apply]
  split_ifs <;> rfl

theorem monomial_eq_pow_mul_prod_erase (α : Fin d → Fin (q + 1)) :
    NilpotentLifting.monomial t α = t l ^ (α l : ℕ) * ∏ i ∈ Finset.univ.erase l, t i ^ (α i : ℕ) := by
  unfold NilpotentLifting.monomial
  exact (Finset.mul_prod_erase Finset.univ (fun i => t i ^ (α i : ℕ)) (Finset.mem_univ l)).symm

theorem prod_erase_pow_cyclicShiftExponent (α : Fin d → Fin (q + 1)) :
    ∏ i ∈ Finset.univ.erase l, t i ^ (cyclicShiftExponent l α i : ℕ) = ∏ i ∈ Finset.univ.erase l, t i ^ (α i : ℕ) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [cyclicShiftExponent_apply, if_neg (Finset.ne_of_mem_erase hi)]

theorem coord_mul_monomial (α : Fin d → Fin (q + 1)) :
    t l * NilpotentLifting.monomial t α = (if α l = Fin.last q then t l else 1) ^ (q + 1) * NilpotentLifting.monomial t (cyclicShiftExponent l α) := by
  rw [monomial_eq_pow_mul_prod_erase t l α, monomial_eq_pow_mul_prod_erase t l (cyclicShiftExponent l α), prod_erase_pow_cyclicShiftExponent, cyclicShiftExponent_apply, if_pos rfl]
  by_cases h : α l = Fin.last q
  · rw [if_pos h, h, finRotate_last, Fin.val_last, Fin.val_zero, pow_zero]
    ring
  · rw [if_neg h, one_pow, coe_finRotate_of_ne_last h]
    ring

theorem prod_pow_eq_pow_mul_monomial_mod (γ : Fin d → ℕ) :
    ∏ j, t j ^ γ j = (∏ j, t j ^ (γ j / (q + 1))) ^ (q + 1) *
      NilpotentLifting.monomial t (fun j => (⟨γ j % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1))) := by
  unfold NilpotentLifting.monomial
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  exact (Nat.div_add_mod' (γ j) (q + 1)).symm.trans (by ring)

theorem exists_prod_pow_div_eq_coord_mul (ht : NilpotentLifting.IsPBasis (q + 1) t) (γ : Fin d → ℕ) (hγ : γ l = 0) (z : R)
    (hz : ∏ j, t j ^ γ j = t l * z) : ∃ z', ∏ j, t j ^ (γ j / (q + 1)) = t l * z' := by
  classical
  set α0 : Fin d → Fin (q + 1) := fun j => ⟨γ j % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ with hα0
  set T := ∏ j, t j ^ (γ j / (q + 1)) with hT
  let c1 : (Fin d → Fin (q + 1)) → R := fun α => if α = α0 then T else 0
  obtain ⟨c, hc, -⟩ := ht z
  let c2 : (Fin d → Fin (q + 1)) → R := fun β =>
    c ((cyclicShiftExponent l).symm β) * (if ((cyclicShiftExponent l).symm β) l = Fin.last q then t l else 1)
  have h1 : ∏ j, t j ^ γ j = ∑ α, c1 α ^ (q + 1) * NilpotentLifting.monomial t α := by
    rw [prod_pow_eq_pow_mul_monomial_mod (q := q) t γ, Finset.sum_eq_single α0]
    · simp only [c1, if_pos rfl]; rfl
    · intro b _ hb
      simp only [c1, if_neg hb, zero_pow (Nat.succ_ne_zero q), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∏ j, t j ^ γ j = ∑ β, c2 β ^ (q + 1) * NilpotentLifting.monomial t β := by
    rw [hz, hc, Finset.mul_sum]
    rw [← Equiv.sum_comp (cyclicShiftExponent l) (fun β => c2 β ^ (q + 1) * NilpotentLifting.monomial t β)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [c2, Equiv.symm_apply_apply]
    rw [mul_pow, mul_assoc, ← coord_mul_monomial]
    ring
  have huniq : c1 = c2 := (ht (∏ j, t j ^ γ j)).unique h1 h2
  have hl0 : (cyclicShiftExponent l).symm α0 l = Fin.last q := by
    have e : cyclicShiftExponent l ((cyclicShiftExponent l).symm α0) l = α0 l := by rw [Equiv.apply_symm_apply]
    rw [cyclicShiftExponent_apply, if_pos rfl] at e
    have e2 : α0 l = 0 := Fin.ext (by simp [α0, hγ])
    rw [e2] at e
    rw [← finRotate_last] at e
    exact (finRotate (q + 1)).injective e
  have := congrFun huniq α0
  simp only [c1, c2, if_pos rfl, if_pos hl0] at this
  exact ⟨c ((cyclicShiftExponent l).symm α0), by rw [this, mul_comm]⟩

theorem exists_coord_mul_eq_one_of_dvd_prod_pow (hq : 1 ≤ q) (ht : NilpotentLifting.IsPBasis (q + 1) t) :
    ∀ (N : ℕ) (γ : Fin d → ℕ), ∑ j, γ j ≤ N → γ l = 0 → ∀ z : R, ∏ j, t j ^ γ j = t l * z → ∃ w, 1 = t l * w := by
  intro N
  induction N with
  | zero =>
    intro γ hN _ z hz
    have h0 : ∀ j, γ j = 0 := fun j => by
      have := Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); omega
    refine ⟨z, ?_⟩
    rw [← hz]; simp [h0]
  | succ N ih =>
    intro γ hN hγ z hz
    by_cases h0 : ∀ j, γ j = 0
    · exact ⟨z, by rw [← hz]; simp [h0]⟩
    · push Not at h0
      obtain ⟨j0, hj0⟩ := h0
      obtain ⟨z', hz'⟩ := exists_prod_pow_div_eq_coord_mul t l ht γ hγ z hz
      refine ih (fun j => γ j / (q + 1)) ?_ (by simp [hγ]) z' hz'
      have hlt : ∑ j, γ j / (q + 1) < ∑ j, γ j := by
        apply Finset.sum_lt_sum (fun j _ => Nat.div_le_self _ _)
        exact ⟨j0, Finset.mem_univ _, Nat.div_lt_self (Nat.pos_of_ne_zero hj0) (by omega)⟩
      omega

end

theorem one_mem_span_of_prod_pow_mem {S : Type*} [CommRing S] {p d : ℕ} (hp : p.Prime) {t : Fin d → S}
    (ht : NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))) (l : Fin d) (γ : Fin d → ℕ)
    (hγ : γ l = 0) (h : ∏ j, t j ^ γ j ∈ Ideal.span {(p : S), t l}) : (1 : S) ∈ Ideal.span {(p : S), t l} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hq : 1 ≤ q := by have := hp.two_le; omega
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  set mk := Ideal.Quotient.mk (Ideal.span {((q + 1 : ℕ) : S)})
  have hp0 : mk ((q + 1 : ℕ) : S) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hz : ∏ j, mk (t j) ^ γ j = mk (t l) * mk b := by
    have := congrArg mk hab
    simp only [map_add, map_mul, map_prod, map_pow, hp0, mul_zero, zero_add] at this
    rw [← this, mul_comm]
  obtain ⟨w, hw⟩ := exists_coord_mul_eq_one_of_dvd_prod_pow (fun i => mk (t i)) l hq ht _ γ le_rfl hγ (mk b) hz
  obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
  have hm : (1 : S) - t l * w' ∈ Ideal.span {((q + 1 : ℕ) : S)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, ← hw, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
  exact Ideal.mem_span_pair.2 ⟨c, w', by rw [hc]; ring⟩

section
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint

variable {p n : ℕ} {S A : Type u} [CommRing S] [CommRing A]

theorem exists_ringHom_quotient_of_chartOfAffine (C : StrictLogChart p n S) {X : A} (E : ChartOfAffine C A (Ideal.span {X})) :
    ∃ ψ : S →+* A ⧸ Ideal.span {X}, ∀ (a : A) (s : S),
      Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a → ψ s = Ideal.Quotient.mk _ a := by
  obtain ⟨e, he⟩ := FrobeniusIdealRefinement.exists_ringEquiv_adicCompletion_of_chartOfAffine C E
  let q1 : A ⧸ Ideal.span {X} ^ 1 ≃+* A ⧸ Ideal.span {X} := Ideal.quotEquivOfEq (pow_one _)
  refine ⟨q1.toRingHom.comp ((AdicCompletion.evalₐ (Ideal.span {X}) 1).toRingHom.comp
    (e.toRingHom.comp (Ideal.Quotient.mk _))), fun a s hs => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
  rw [hs, he, AlgHom.commutes]
  rfl

theorem one_not_mem_span_coord_of_mem_prime (C : StrictLogChart p n S) {X : A} (E : ChartOfAffine C A (Ideal.span {X}))
    (hX : E.ι X = Ideal.Quotient.mk _ C.monomial) (q : Ideal A) (hq : q.IsPrime) (hXq : X ∈ q) (l : Fin n) (y : A)
    (hy : E.ι y = Ideal.Quotient.mk _ (C.coord l)) (hyq : y ∈ q) : (1 : S) ∉ Ideal.span {(p : S), C.coord l} := by
  intro h1
  obtain ⟨ψ, hψ⟩ := exists_ringHom_quotient_of_chartOfAffine C E
  have hFF : ψ (C.definingEquation p) = 0 := by
    rw [hψ 0 _ (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _), map_zero]
  have hxα : ψ C.monomial = 0 := by
    rw [hψ X _ hX.symm, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hp : ψ (p : S) = 0 := by
    have e : (p : S) = C.definingEquation p + C.monomial * C.g := by rw [definingEquation_eq]; ring
    rw [e, map_add, map_mul, hFF, hxα, zero_mul, add_zero]
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
  have e1 := congrArg ψ hab
  rw [map_add, map_mul, map_mul, hp, mul_zero, zero_add, map_one, hψ y _ hy.symm] at e1
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (ψ b)
  rw [← hb', ← map_mul] at e1
  have hm : b' * y - 1 ∈ Ideal.span {X} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e1, map_one, sub_self]
  have hsX : Ideal.span {X} ≤ q := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hXq
  have h1q : (1 : A) ∈ q := by
    have e : (1 : A) = b' * y - (b' * y - 1) := by ring
    rw [e]; exact q.sub_mem (q.mul_mem_left _ hyq) (hsX hm)
  exact hq.ne_top ((Ideal.eq_top_iff_one _).2 h1q)

theorem exponent_eq_of_associated_monomial [Fact p.Prime] [IsDomain A] (C : StrictLogChart p n S) {X : A} (E : ChartOfAffine C A (Ideal.span {X}))
    (yA : Fin n → A) (hyA : ∀ l, E.ι (yA l) = Ideal.Quotient.mk _ (C.coord l)) (hX : X = ∏ l, yA l ^ C.α l)
    (β : Fin n → ℕ) (hβα : ∀ l, β l ≠ 0 → C.α l ≠ 0) (r1 r2 : A) (e1 : ∏ l, yA l ^ β l = r1 * X)
    (e2 : X = r2 * ∏ l, yA l ^ β l) (q : Ideal A) (hq : q.IsPrime) (l : Fin n) (hl : yA l ∈ q) :
    β l = C.α l := by
  classical
  have hpp : p.Prime := Fact.out
  by_cases hαl : C.α l = 0
  · by_contra hne; exact hβα l (by omega) hαl
  have hιprod : ∀ γ : Fin n → ℕ, E.ι (∏ l, yA l ^ γ l) = Ideal.Quotient.mk _ (∏ l, C.coord l ^ γ l) := by
    intro γ; simp only [map_prod, map_pow, hyA]
  have hXι : E.ι X = Ideal.Quotient.mk _ C.monomial := by
    have h := hιprod C.α
    rw [← hX] at h
    exact h
  have hdvd : ∀ γ : Fin n → ℕ, γ l ≠ 0 → yA l ∣ ∏ j, yA j ^ γ j := fun γ hγ =>
    (dvd_pow_self _ hγ).trans (Finset.dvd_prod_of_mem (fun j => yA j ^ γ j) (Finset.mem_univ l))
  have hXq : X ∈ q := by
    obtain ⟨z, hz⟩ := hdvd C.α hαl
    rw [hX, hz]; exact q.mul_mem_right _ hl
  have hX0 : X ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.generator_ne_zero C E
  set μ : Fin n → ℕ := fun j => min (β j) (C.α j) with hμ
  set γ : Fin n → ℕ := fun j => β j - μ j with hγ
  set δ : Fin n → ℕ := fun j => C.α j - μ j with hδ
  have hsplit : ∀ (T : Fin n → A) (e d : Fin n → ℕ), (∀ j, e j = μ j + d j) →
      ∏ j, T j ^ e j = (∏ j, T j ^ μ j) * ∏ j, T j ^ d j := by
    intro T e d h
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => by rw [h j, pow_add])
  have hβs := hsplit yA β γ (fun j => by simp only [hγ, hμ]; omega)
  have hαs := hsplit yA C.α δ (fun j => by simp only [hδ, hμ]; omega)
  have hμ0 : ∏ j, yA j ^ μ j ≠ 0 := fun h0 => hX0 (by rw [hX, hαs, h0, zero_mul])
  have c1 : ∏ j, yA j ^ γ j = r1 * ∏ j, yA j ^ δ j := by
    apply mul_left_cancel₀ hμ0; rw [← hβs, e1, hX, hαs]; ring
  have c2 : ∏ j, yA j ^ δ j = r2 * ∏ j, yA j ^ γ j := by
    apply mul_left_cancel₀ hμ0; rw [← hαs, ← hX, e2, hβs]; ring
  have key : ∀ (g d : Fin n → ℕ) (r : A), ∏ j, yA j ^ g j = r * ∏ j, yA j ^ d j → g l = 0 → d l ≠ 0 → False := by
    intro g d r hr hg hd
    obtain ⟨R1, hR1⟩ := Ideal.Quotient.mk_surjective (E.ι r)
    have hm : (∏ j, C.coord j ^ g j) - R1 * ∏ j, C.coord j ^ d j ∈ Ideal.span {C.definingEquation p} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hR1, ← hιprod, ← hιprod, ← map_mul, ← hr,
        sub_self]
    obtain ⟨hh, hhh⟩ := Ideal.mem_span_singleton'.1 hm
    have htd : ∀ (e : Fin n → ℕ), e l ≠ 0 → C.coord l ∣ ∏ j, C.coord j ^ e j := fun e he =>
      (dvd_pow_self _ he).trans (Finset.dvd_prod_of_mem (fun j => C.coord j ^ e j) (Finset.mem_univ l))
    obtain ⟨P1, hP1⟩ := htd d hd
    obtain ⟨P2, hP2⟩ := htd C.α hαl
    have hmem : ∏ j, C.coord j ^ g j ∈ Ideal.span {(p : S), C.coord l} := by
      refine Ideal.mem_span_pair.2 ⟨hh, R1 * P1 - hh * P2 * C.g, ?_⟩
      have e3 : C.definingEquation p = (p : S) - (∏ j, C.coord j ^ C.α j) * C.g := definingEquation_eq C
      rw [e3, hP2] at hhh
      rw [hP1] at hhh
      linear_combination hhh
    exact one_not_mem_span_coord_of_mem_prime C E hXι q hq hXq l (yA l) (hyA l) hl
      (one_mem_span_of_prod_pow_mem hpp C.fpair.2.2 l g hg hmem)
  by_contra hne
  by_cases hg : γ l = 0
  · exact key γ δ r1 c1 hg (by simp only [hδ, hμ, hγ] at hg ⊢; omega)
  · exact key δ γ r2 c2 (by simp only [hδ, hμ, hγ] at hg ⊢; omega) hg

theorem exists_prod_pow_eq_mul_unit {M : Type*} [CommMonoid M] (T : Fin n → M) (β α : Fin n → ℕ)
    (h : ∀ l, β l ≠ α l → IsUnit (T l)) : ∃ w : Mˣ, ∏ l, T l ^ β l = (∏ l, T l ^ α l) * w := by
  classical
  have hl : ∀ l, ∃ u : Mˣ, T l ^ β l = T l ^ α l * u := by
    intro l
    by_cases hb : β l = α l
    · exact ⟨1, by rw [hb, Units.val_one, mul_one]⟩
    · obtain ⟨v, hv⟩ := h l hb
      refine ⟨v ^ β l * (v ^ α l)⁻¹, ?_⟩
      rw [← hv, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      rw [mul_left_comm, mul_inv_cancel, mul_one]
  choose u hu using hl
  exact ⟨∏ l, u l, by rw [Units.coe_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun l _ => hu l⟩

theorem exists_chartOfAffine_localizationAway [hp : Fact p.Prime] (C : StrictLogChart p n S) {X : A} (E : ChartOfAffine C A (Ideal.span {X})) (f : A)
    (A1 : Type u) [CommRing A1] [Algebra A A1] [IsLocalization.Away f A1] :
    ∃ (S1 : Type u) (_ : CommRing S1) (C1 : StrictLogChart p n S1) (E1 : ChartOfAffine C1 A1 (Ideal.span {algebraMap A A1 X}))
      (θ1 : S →+* S1), C1.xs = C.xs ∧ C1.α = C.α ∧ (∀ l, C1.coord l = θ1 (C.coord l)) ∧ C1.definingEquation p = θ1 (C.definingEquation p) ∧
      ∀ (a : A) (s : S), Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a →
        E1.ι (algebraMap A A1 a) = Ideal.Quotient.mk _ (θ1 s) := by
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (E.ι f)
  obtain ⟨E1, hE1⟩ := exists_refine_chartOfAffine_away hp.out adicCompletionNoetherian C E f h hh.symm A1
  have hspan : (Ideal.span {X}).map (algebraMap A A1) = Ideal.span {algebraMap A A1 X} := by
    rw [Ideal.map_span, Set.image_singleton]
  refine ⟨_, _, FrobeniusIdealRefinement.refine hp.out adicCompletionNoetherian C h, ChartIdealCongruence.congrIdeal E1 hspan, refinementMap C h, rfl, rfl,
    refine_coord hp.out adicCompletionNoetherian C h, refine_definingEquation hp.out adicCompletionNoetherian C h, ?_⟩
  intro a s hs
  show E1.ι _ = _
  rw [hE1, ← hs, refinementQuotientMap_mk]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AffineChartMonomials
