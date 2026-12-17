import Desingularization.SemistableReduction.TaylorPolydiscs.PolynomialCoaction
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  {γ : Matrix (Fin n) (Fin n) κ[X]} {γA : A →ₐ[κ] A[X]}

theorem sum_coeff_mul_coeff_eq_choose_mul [Infinite κ]
    (hγadd : ∀ s t : κ, γ.map (eval (s + t)) = γ.map (eval s) * γ.map (eval t)) (i r : Fin n) (m l : ℕ) :
    ∑ k, (γ i k).coeff m * (γ k r).coeff l = ((l + m).choose l : κ) * (γ i r).coeff (l + m) := by
  have hP : (map C (γ i r)).comp (X + C X) = ∑ k, map C (γ i k) * C (γ k r) := by
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_eval_map_eval_eq_zero
    intro s t
    have hc : (evalRingHom t).comp (C : κ →+* κ[X]) = RingHom.id κ := by ext; simp
    have e := congrFun (congrFun (hγadd s t) i) r
    simp only [Matrix.map_apply, Matrix.mul_apply] at e
    rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_map, hc, Polynomial.map_id, eval_sub,
      eval_comp, Polynomial.map_sum, eval_finsetSum]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, coe_evalRingHom, eval_X, eval_add,
      eval_C, Polynomial.map_mul, eval_mul, Polynomial.map_map, hc, Polynomial.map_id]
    rw [e, sub_self]
  have := congrArg (fun P => (P.coeff m).coeff l) hP
  simp only [coeff_coeff_comp_X_add_C_X] at this
  rw [this, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul_C, coeff_map, coeff_C_mul]

theorem coeff_coaction_coeff_eq_choose_mul [Infinite κ] (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (hγadd : ∀ s t : κ, γ.map (eval (s + t)) = γ.map (eval s) * γ.map (eval t)) (f : A) (l m : ℕ) :
    (γA ((γA f).coeff m)).coeff l = ((l + m).choose l : A) * (γA f).coeff (l + m) := by
  let Φ1 : A →ₐ[κ] A[X][X] := (Polynomial.mapAlgHom γA).comp γA
  let Φ2 : A →ₐ[κ] A[X][X] := ((Polynomial.aeval (X + C X : A[X][X])).restrictScalars κ).comp
    ((Polynomial.mapAlgHom (IsScalarTower.toAlgHom κ A A[X])).comp γA)
  have h1 : ∀ f m l, ((Φ1 f).coeff m).coeff l = (γA ((γA f).coeff m)).coeff l := by
    intros; simp [Φ1, coeff_map]
  have h2 : ∀ f m l, ((Φ2 f).coeff m).coeff l = ((l + m).choose l : A) * (γA f).coeff (l + m) := by
    intro f m l
    have : Φ2 f = ((γA f).map C).comp (X + C X) := by
      simp [Φ2, comp_eq_aeval]
    rw [this, coeff_coeff_comp_X_add_C_X]
  have key : Φ1 = Φ2 := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨i, rfl⟩
    ext m l
    rw [h1, h2, coeff_coaction_apply_basis hgb, map_sum, finsetSum_coeff, coeff_coaction_apply_basis hgb, Finset.mul_sum]
    simp only [map_smul, Polynomial.coeff_smul, coeff_coaction_apply_basis hgb, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_coeff_mul_coeff_eq_choose_mul hγadd, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have := congrArg (fun φ => ((φ f).coeff m).coeff l) key
  rw [h1, h2] at this
  exact this

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants
