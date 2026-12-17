import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.AllRanks.Local.Slicing.Statements

set_option linter.style.longLine false

namespace Foliation.AllRanks.Local.Slicing

section

open MvPolynomial

section Gen

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι]

noncomputable def bihomogenize (Q : MvPolynomial ι k) (d : ℕ) : MvPolynomial (ι ⊕ ι) k :=
  ∑ m ∈ Q.support, C (coeff m Q) * ∏ l, (X (Sum.inl l) ^ m l * X (Sum.inr l) ^ (d - m l))

theorem aeval_bihomogenize {A : Type*} [CommRing A] [Algebra k A] (F G : ι → A) (Q : MvPolynomial ι k) (d : ℕ) :
    aeval (Sum.elim F G) (bihomogenize Q d) =
      ∑ m ∈ Q.support, algebraMap k A (coeff m Q) * ∏ l, (F l ^ m l * G l ^ (d - m l)) := by
  simp [bihomogenize, map_sum, map_mul, map_prod, map_pow, aeval_X]

theorem aeval_eq_sum_support_coeff_mul_prod {A : Type*} [CommRing A] [Algebra k A] (x : ι → A) (Q : MvPolynomial ι k) :
    aeval x Q = ∑ m ∈ Q.support, algebraMap k A (coeff m Q) * ∏ l, x l ^ m l := by
  rw [aeval_def, eval₂_eq']

theorem le_totalDegree_of_mem_support {Q : MvPolynomial ι k} {m : ι →₀ ℕ} (hm : m ∈ Q.support) (l : ι) :
    m l ≤ Q.totalDegree :=
  (monomial_le_degreeOf l hm).trans (degreeOf_le_totalDegree Q l)

theorem aeval_bihomogenize_eq_prod_pow_mul_aeval_div {K : Type*} [Field K] [Algebra k K] (F G : ι → K) (hG : ∀ l, G l ≠ 0)
    (Q : MvPolynomial ι k) (d : ℕ) (hd : ∀ m ∈ Q.support, ∀ l, m l ≤ d) :
    aeval (Sum.elim F G) (bihomogenize Q d) = (∏ l, G l ^ d) * aeval (fun l => F l / G l) Q := by
  rw [aeval_bihomogenize, aeval_eq_sum_support_coeff_mul_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  have h1 : G l ^ d = G l ^ m l * G l ^ (d - m l) := by rw [← pow_add, Nat.add_sub_cancel' (hd m hm l)]
  rw [h1, div_pow]
  field_simp [pow_ne_zero _ (hG l)]

end Gen

section Transfer

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

theorem algebraicIndependent_div_of_algHom_eq {A B T : Type*} [Field A] [Field B] [CommRing T] [Algebra k A] [Algebra k B] [Algebra k T]
    (RA : Subalgebra k A) (RB : Subalgebra k B) (F G : ι → RA) (fb gb : ι → RB)
    (hgb : ∀ l, (gb l : B) ≠ 0)
    (Ψ : RA →ₐ[k] T) (τ : RB →ₐ[k] T) (hτ : Function.Injective τ)
    (hF : ∀ l, Ψ (F l) = τ (fb l)) (hG : ∀ l, Ψ (G l) = τ (gb l))
    (hind : AlgebraicIndependent k (fun l => (fb l : B) / gb l)) :
    AlgebraicIndependent k (fun l => (F l : A) / G l) := by
  rw [algebraicIndependent_iff] at hind ⊢
  intro Q hQ
  apply hind Q
  set d := Q.totalDegree
  have hd : ∀ m ∈ Q.support, ∀ l, m l ≤ d := fun m hm l => le_totalDegree_of_mem_support hm l

  have hG0 : ∀ l, (G l : A) ≠ 0 := by
    intro l h
    have : G l = 0 := Subtype.ext h
    have h2 := hG l
    rw [this, map_zero] at h2
    exact hgb l (congrArg Subtype.val (hτ (h2.symm.trans (map_zero τ).symm)))
  have hA : aeval (Sum.elim F G) (bihomogenize Q d) = 0 := by
    apply Subtype.ext
    have h1 : ((aeval (Sum.elim F G) (bihomogenize Q d) : RA) : A) = aeval (RA.val ∘ Sum.elim F G) (bihomogenize Q d) :=
      MvPolynomial.comp_aeval_apply _ RA.val _
    rw [h1]
    have h2 : RA.val ∘ Sum.elim F G = Sum.elim (fun l => (F l : A)) (fun l => (G l : A)) := by
      funext v; cases v <;> rfl
    rw [h2, aeval_bihomogenize_eq_prod_pow_mul_aeval_div _ _ hG0 Q d hd, hQ, mul_zero]
    rfl
  have hT : τ (aeval (Sum.elim fb gb) (bihomogenize Q d)) = 0 := by
    have e1 : τ (aeval (Sum.elim fb gb) (bihomogenize Q d)) = aeval (τ ∘ Sum.elim fb gb) (bihomogenize Q d) :=
      MvPolynomial.comp_aeval_apply _ τ _
    have e2 : Ψ (aeval (Sum.elim F G) (bihomogenize Q d)) = aeval (Ψ ∘ Sum.elim F G) (bihomogenize Q d) :=
      MvPolynomial.comp_aeval_apply _ Ψ _
    have e3 : Ψ ∘ Sum.elim F G = τ ∘ Sum.elim fb gb := by
      funext v; cases v with
      | inl l => exact hF l
      | inr l => exact hG l
    rw [e1, ← e3, ← e2, hA, map_zero]
  have hB := hτ (hT.trans (map_zero τ).symm)
  have hB' := congrArg Subtype.val hB
  have h1 : ((aeval (Sum.elim fb gb) (bihomogenize Q d) : RB) : B) = aeval (RB.val ∘ Sum.elim fb gb) (bihomogenize Q d) :=
    MvPolynomial.comp_aeval_apply _ RB.val _
  have h2 : RB.val ∘ Sum.elim fb gb = Sum.elim (fun l => (fb l : B)) (fun l => (gb l : B)) := by
    funext v; cases v <;> rfl
  rw [h1, h2, aeval_bihomogenize_eq_prod_pow_mul_aeval_div _ _ hgb Q d hd] at hB'
  have hprod : (∏ l, (gb l : B) ^ d) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hgb l)
  exact (mul_eq_zero.mp hB').resolve_left hprod

theorem exists_clear_denominators_aeval_div {A L : Type*} [Field A] [Field L] [Algebra k A] [Algebra k L]
    (RA : Subalgebra k A) (Φ : RA →ₐ[k] L) (F G : ι → RA) (hG : ∀ l, (G l : A) ≠ 0) (hΦG : ∀ l, Φ (G l) ≠ 0)
    (Q : MvPolynomial ι k) :
    ∃ a b : RA, (b : A) ≠ 0 ∧ aeval (fun l => (F l : A) / G l) Q = a / b ∧
      Φ a = Φ b * aeval (fun l => Φ (F l) / Φ (G l)) Q := by
  set d := Q.totalDegree
  have hd : ∀ m ∈ Q.support, ∀ l, m l ≤ d := fun m hm l => le_totalDegree_of_mem_support hm l
  refine ⟨aeval (Sum.elim F G) (bihomogenize Q d), ∏ l, G l ^ d, ?_, ?_, ?_⟩
  · have hc : ((∏ l, G l ^ d : RA) : A) = ∏ l, (G l : A) ^ d := by simp
    rw [hc]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hG l)
  · have h1 : ((aeval (Sum.elim F G) (bihomogenize Q d) : RA) : A) = aeval (RA.val ∘ Sum.elim F G) (bihomogenize Q d) :=
      MvPolynomial.comp_aeval_apply _ RA.val _
    have h2 : RA.val ∘ Sum.elim F G = Sum.elim (fun l => (F l : A)) (fun l => (G l : A)) := by
      funext v; cases v <;> rfl
    rw [h1, h2, aeval_bihomogenize_eq_prod_pow_mul_aeval_div _ _ hG Q d hd]
    have hprod : (∏ l, (G l : A) ^ d) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hG l)
    have hc : ((∏ l, G l ^ d : RA) : A) = ∏ l, (G l : A) ^ d := by simp
    rw [hc]
    field_simp
  · have e2 : Φ (aeval (Sum.elim F G) (bihomogenize Q d)) = aeval (Φ ∘ Sum.elim F G) (bihomogenize Q d) :=
      MvPolynomial.comp_aeval_apply _ Φ _
    have h2 : Φ ∘ Sum.elim F G = Sum.elim (fun l => Φ (F l)) (fun l => Φ (G l)) := by
      funext v; cases v <;> rfl
    rw [e2, h2, aeval_bihomogenize_eq_prod_pow_mul_aeval_div _ _ hΦG Q d hd, map_prod]
    simp only [map_pow]

theorem exists_algHom_adjoin_div_of_algebraicIndependent {A L : Type*} [Field A] [Field L] [Algebra k A] [Algebra k L]
    (RA : Subalgebra k A) (Φ : RA →ₐ[k] L) (F G : ι → RA) (hG : ∀ l, (G l : A) ≠ 0) (hΦG : ∀ l, Φ (G l) ≠ 0)
    (hx : AlgebraicIndependent k (fun l => (F l : A) / G l)) :
    ∃ θ : Algebra.adjoin k (Set.range (fun l => (F l : A) / G l)) →ₐ[k] L,
      (∀ c : Algebra.adjoin k (Set.range (fun l => (F l : A) / G l)),
        ∃ a b : RA, (b : A) ≠ 0 ∧ (c : A) = a / b ∧ Φ a = Φ b * θ c) ∧
      ∀ l, θ ⟨(F l : A) / G l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ = Φ (F l) / Φ (G l) := by
  refine ⟨(aeval (fun l => Φ (F l) / Φ (G l))).comp hx.aevalEquiv.symm.toAlgHom, fun c => ?_, fun l => ?_⟩
  · set Q := hx.aevalEquiv.symm c
    have hc : (c : A) = aeval (fun l => (F l : A) / G l) Q := by
      rw [← hx.algebraMap_aevalEquiv, show hx.aevalEquiv Q = c from hx.aevalEquiv.apply_symm_apply c]; rfl
    obtain ⟨a, b, hb, hab, hΦ⟩ := exists_clear_denominators_aeval_div RA Φ F G hG hΦG Q
    exact ⟨a, b, hb, hc.trans hab, hΦ⟩
  · have h1 : hx.aevalEquiv (X l) = ⟨(F l : A) / G l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ :=
      Subtype.ext ((hx.algebraMap_aevalEquiv _).trans (aeval_X _ _))
    show aeval _ (hx.aevalEquiv.symm _) = _
    rw [← h1, AlgEquiv.symm_apply_apply, aeval_X]

end Transfer

end

end Foliation.AllRanks.Local.Slicing
