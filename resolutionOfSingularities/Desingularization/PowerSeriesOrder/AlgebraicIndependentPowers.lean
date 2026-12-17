import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

universe u
namespace Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers
open MvPolynomial

section
variable {κ : Type u} [Field κ]

lemma aeval_cons_eq_eval₂_finSuccEquiv {m : ℕ} {B : Type u} [CommRing B] [Algebra κ B] (a : B) (w : Fin m → B)
    (G : MvPolynomial (Fin (m + 1)) κ) :
    aeval (Fin.cons a w : Fin (m + 1) → B) G =
      Polynomial.eval₂ (aeval w : MvPolynomial (Fin m) κ →ₐ[κ] B).toRingHom a (finSuccEquiv κ m G) := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, show (C c : MvPolynomial (Fin (m + 1)) κ) = algebraMap κ _ c from rfl,
      AlgEquiv.commutes, Polynomial.algebraMap_apply, Polynomial.eval₂_C]
    simp
  | add f g hf hg => rw [map_add, map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hf]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

theorem false_of_relations_map_to_cons_zero {m : ℕ} {A : Type u} [CommRing A] [Algebra κ A]
    (W : Fin m → MvPolynomial (Fin m) κ) (F : MvPolynomial (Fin m) κ) (hF : F ≠ 0)
    (z : Fin m → A) (hz : AlgebraicIndependent κ z)
    (push : ∀ G : MvPolynomial (Fin (m + 1)) κ,
      aeval (Fin.cons F W : Fin (m + 1) → MvPolynomial (Fin m) κ) G = 0 →
      aeval (Fin.cons 0 z : Fin (m + 1) → A) G = 0) : False := by
  have hnot : ¬ AlgebraicIndependent κ (Fin.cons F W : Fin (m + 1) → MvPolynomial (Fin m) κ) := by
    intro h
    have h1 := h.lift_cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at h1
    simp at h1
  obtain ⟨G, hG0, hG⟩ : ∃ G : MvPolynomial (Fin (m + 1)) κ, G ≠ 0 ∧
      aeval (Fin.cons F W : Fin (m + 1) → MvPolynomial (Fin m) κ) G = 0 := by
    by_contra H
    push Not at H
    apply hnot
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro G hG
    by_contra hne
    exact H G hne hG
  set P := finSuccEquiv κ m G with hPdef
  have hP : P ≠ 0 := by
    intro h0; apply hG0
    have := congrArg (finSuccEquiv κ m).symm h0
    simpa [hPdef] using this
  obtain ⟨P₁, hdec, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  simp only [map_zero, sub_zero] at hdec hndvd
  rw [Polynomial.X_dvd_iff] at hndvd
  have key := hG
  rw [aeval_cons_eq_eval₂_finSuccEquiv, ← hPdef, hdec, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at key
  have h0 : Polynomial.eval₂ (aeval W : MvPolynomial (Fin m) κ →ₐ[κ] _).toRingHom F P₁ = 0 :=
    (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hF)
  have h1 : aeval (Fin.cons F W : Fin (m + 1) → MvPolynomial (Fin m) κ)
      ((finSuccEquiv κ m).symm P₁) = 0 := by
    rw [aeval_cons_eq_eval₂_finSuccEquiv, AlgEquiv.apply_symm_apply]; exact h0
  have h2 := push _ h1
  rw [aeval_cons_eq_eval₂_finSuccEquiv, AlgEquiv.apply_symm_apply, Polynomial.eval₂_at_zero] at h2
  exact hndvd ((injective_iff_map_eq_zero _).1 hz _ h2)

end

section

theorem algebraicIndependent_pow {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {m : ℕ} (y : Fin m → A)
    (hy : AlgebraicIndependent κ y) {q : ℕ} (hq : 0 < q) :
    AlgebraicIndependent κ (fun l => y l ^ q) := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro G hG
  have e : aeval y (expand q G) = aeval (fun l => y l ^ q) G := by
    have : (aeval (R := κ) y).comp (expand (R := κ) q) = aeval (fun l => y l ^ q) := by
      apply MvPolynomial.algHom_ext; intro i; simp [expand_X]
    rw [← this]; rfl
  exact (expand_eq_zero hq).1 ((injective_iff_map_eq_zero _).1 hy _ (e.trans hG))

theorem algebraicIndependent_map {κ κ' : Type u} [Field κ] [Field κ'] (ι : κ →+* κ') {m : ℕ}
    (y : Fin m → MvPowerSeries (Fin m) κ) (hy : AlgebraicIndependent κ y) :
    AlgebraicIndependent κ' (fun l => MvPowerSeries.map ι (y l)) := by
  classical
  let _ : Algebra κ κ' := ι.toAlgebra
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro G hG
  by_contra hne
  obtain ⟨I0, hI0⟩ : ∃ I0, G.coeff I0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (MvPolynomial.ext _ _ (by simpa using h))
  let b := Module.Basis.ofVectorSpace κ κ'
  obtain ⟨i0, hi0⟩ : ∃ i, b.repr (G.coeff I0) i ≠ 0 := by
    by_contra h; push Not at h; apply hI0
    have : b.repr (G.coeff I0) = 0 := by ext i; simp [h i]
    simpa using congrArg b.repr.symm this
  let lam : κ' →ₗ[κ] κ := b.coord i0
  have hlam : lam (G.coeff I0) ≠ 0 := by simpa [lam] using hi0
  let Gl : MvPolynomial (Fin m) κ := ∑ I ∈ G.support, monomial I (lam (G.coeff I))
  have hGl : aeval y Gl = 0 := by
    ext J
    have hc := congrArg (MvPowerSeries.coeff J) hG
    rw [aeval_def, eval₂_eq, map_sum] at hc
    simp only [map_zero] at hc
    have hc2 := congrArg lam hc
    rw [map_sum, map_zero] at hc2
    rw [map_sum, map_sum, map_zero]
    rw [← hc2]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [aeval_monomial, ← Algebra.smul_def, MvPowerSeries.coeff_smul, ← Algebra.smul_def,
      MvPowerSeries.coeff_smul]
    have hp : (∏ i ∈ d.support, MvPowerSeries.map ι (y i) ^ d i) =
        MvPowerSeries.map ι (d.prod fun i k => y i ^ k) := by
      rw [Finsupp.prod, map_prod]; simp [map_pow]
    rw [hp, MvPowerSeries.coeff_map]
    have e2 : G.coeff d * ι (MvPowerSeries.coeff J (d.prod fun i k => y i ^ k)) =
        (MvPowerSeries.coeff J (d.prod fun i k => y i ^ k)) • G.coeff d := by
      rw [mul_comm]; exact (Algebra.smul_def _ _).symm
    rw [e2, map_smul, smul_eq_mul, mul_comm]
  have h0 : Gl = 0 := (injective_iff_map_eq_zero _).1 hy _ hGl
  have := congrArg (MvPolynomial.coeff I0) h0
  rw [MvPolynomial.coeff_zero_apply] at this
  simp only [Gl, coeff_sum, coeff_monomial] at this
  rw [Finset.sum_ite_eq'] at this
  simp only [mem_support_iff, ne_eq, hI0, not_false_eq_true, ite_true] at this
  exact hlam this

end
end Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers
