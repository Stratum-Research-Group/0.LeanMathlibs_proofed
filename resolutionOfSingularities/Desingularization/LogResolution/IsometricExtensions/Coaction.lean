import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.IsometricExtensions.GenericMatrixSubst
universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}

theorem exists_coaction_of_aeval_eq_zero [Infinite κ] (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (γ : Matrix (Fin n) (Fin n) κ[X])
    (hrel : ∀ t : κ, ∀ F : MvPolynomial (Fin n) κ, MvPolynomial.aeval b F = 0 →
      MvPolynomial.aeval (fun i => ∑ j, (γ i j).eval t • b j) F = 0) :
    ∃ γA : A →ₐ[κ] A[X], ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A) := by
  let ψ : MvPolynomial (Fin n) κ →ₐ[κ] A[X] :=
    MvPolynomial.aeval fun i => ∑ j, C (b j) * (γ i j).map (algebraMap κ A)
  have hψ : ∀ F ∈ RingHom.ker (MvPolynomial.aeval b : MvPolynomial (Fin n) κ →ₐ[κ] A), ψ F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    apply eq_zero_of_eval_algebraMap_eq_zero (κ := κ)
    intro t
    have h1 := congrArg (fun φ => φ F) (MvPolynomial.comp_aeval (R := κ)
      (fun i => ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
      ((Polynomial.aeval (algebraMap κ A t)).restrictScalars κ))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h1
    have h2 : (fun i => eval (algebraMap κ A t) (∑ j, C (b j) * (γ i j).map (algebraMap κ A))) =
        fun i => ∑ j, (γ i j).eval t • b j := by
      funext i
      simp only [eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_at_apply, Algebra.smul_def]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2] at h1
    exact h1.trans (hrel t F hF)
  have hsurj : Function.Surjective (MvPolynomial.aeval b : MvPolynomial (Fin n) κ →ₐ[κ] A) := by
    intro x
    have : x ∈ (MvPolynomial.aeval b : MvPolynomial (Fin n) κ →ₐ[κ] A).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
    exact this
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  refine ⟨(Ideal.Quotient.liftₐ _ ψ hψ).comp e.symm.toAlgHom, fun i => ?_⟩
  have : e.symm (b i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    simp [e]
  show Ideal.Quotient.liftₐ _ ψ hψ (e.symm (b i)) = _
  rw [this, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp [ψ]

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  {γ : Matrix (Fin n) (Fin n) κ[X]} {γA : A →ₐ[κ] A[X]}

theorem coeff_apply_eq_sum_coeff_smul (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A)) (i : Fin n) (m : ℕ) :
    (γA (b i)).coeff m = ∑ k, (γ i k).coeff m • b k := by
  rw [hgb, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm]

theorem coeff_zero_apply_eq_self (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (hγ0 : γ.map (eval 0) = 1) (f : A) : (γA f).coeff 0 = f := by
  have h0 : ∀ i j, (γ i j).coeff 0 = (1 : Matrix (Fin n) (Fin n) κ) i j := fun i j => by
    rw [coeff_zero_eq_eval_zero, ← Matrix.map_apply (f := eval 0), hγ0]
  let ev : A[X] →ₐ[κ] A := (Polynomial.aeval (0 : A)).restrictScalars κ
  have hev : ∀ q : A[X], ev q = q.coeff 0 := fun q => by
    simp [ev, coeff_zero_eq_eval_zero]
  have : ev.comp γA = AlgHom.id κ A := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨i, rfl⟩
    rw [AlgHom.comp_apply, hev, coeff_apply_eq_sum_coeff_smul hgb]
    simp [h0, Matrix.one_apply]
  have h := congrArg (fun φ => φ f) this
  simpa [hev] using h

theorem exists_pos_coeff_ne_zero_of_ne_one (hb : LinearIndependent κ b)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (hγ0 : γ.map (eval 0) = 1) (hγ1 : γ ≠ 1) : ∃ f m, 0 < m ∧ (γA f).coeff m ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hγ1
  have hc : ∀ i j m, 0 < m → (γ i j).coeff m = 0 := by
    intro i j m hm
    have h := hcon (b i) m hm
    rw [coeff_apply_eq_sum_coeff_smul hgb] at h
    have := eq_of_sum_smul_eq_of_linearIndependent hb (c := fun k => (γ i k).coeff m) (d := 0) (by simpa using h)
    exact congrFun this j
  have h0 : ∀ i j, (γ i j).coeff 0 = (1 : Matrix (Fin n) (Fin n) κ) i j := fun i j => by
    rw [coeff_zero_eq_eval_zero, ← Matrix.map_apply (f := eval 0), hγ0]
  ext i j m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [h0]; by_cases e : i = j <;> simp [Matrix.one_apply, e]
  · rw [hc i j m hm]; by_cases e : i = j <;> simp [Matrix.one_apply, e, coeff_one, hm.ne']

theorem coeff_apply_algEquiv_eq_of_commute [Infinite κ] (hb : LinearIndependent κ b) (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (g : A ≃ₐ[κ] A) (hg : ∀ i, g (b i) ∈ Submodule.span κ (Set.range b))
    (hc : ∀ t, γ.map (eval t) * matrixOnSpan hb g = matrixOnSpan hb g * γ.map (eval t)) (f : A) (m : ℕ) :
    (γA (g f)).coeff m = g ((γA f).coeff m) := by
  have hpoly : ∀ i k m, ∑ j, (γ i j).coeff m * matrixOnSpan hb g j k = ∑ j, matrixOnSpan hb g i j * (γ j k).coeff m := by
    intro i k m
    have : ∑ j, γ i j * C (matrixOnSpan hb g j k) = ∑ j, C (matrixOnSpan hb g i j) * γ j k := by
      apply Polynomial.funext (R := κ)
      intro t
      have := congrFun (congrFun (hc t) i) k
      simpa [Matrix.mul_apply, eval_finsetSum] using this
    have := congrArg (fun P : κ[X] => P.coeff m) this
    simpa [finsetSum_coeff, coeff_mul_C, coeff_C_mul] using this
  have key : γA.comp (g : A →ₐ[κ] A) = (Polynomial.mapAlgHom (g : A →ₐ[κ] A)).comp γA := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨i, rfl⟩
    apply Polynomial.ext
    intro m
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.coe_mapAlgHom, coeff_map]
    have hgx : ∀ x, (g : A →ₐ[κ] A) x = g x := fun _ => rfl
    simp only [AlgEquiv.coe_toAlgHom, AlgHom.coe_toRingHom, RingHom.coe_coe, hgx]
    rw [coeff_apply_eq_sum_coeff_smul hgb, apply_eq_sum_matrixOnSpan_smul hb g hg i, map_sum, finsetSum_coeff, map_sum]
    simp only [map_smul, Polynomial.coeff_smul, coeff_apply_eq_sum_coeff_smul hgb, apply_eq_sum_matrixOnSpan_smul hb g hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpoly]
  have h := congrArg (fun φ => (φ f).coeff m) key
  simpa [coeff_map] using h

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants
