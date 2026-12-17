import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionComp
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' K'' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') {i : K →ₐ[k] K'} {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''}
  {v'' : ι'' → K''} {c : ι'' → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} {η'' : SeminormPoint vk K''}

theorem exists_coeffsIn_evalLeftVariables_eq_mul_unit (G1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') (R : MvPolynomial ι' K') (hR : CoeffsIn η'.R R) :
    ∃ Qb : MvPolynomial ι K, CoeffsIn η.R Qb ∧ IsUnitIn η'.R (evalHom i v Qb) ∧
      ∃ P : MvPolynomial ι'' K, CoeffsIn η.R P ∧ evalLeftVariables e i v P = R * MvPolynomial.C (evalHom i v Qb) := by
  have im_mul : ∀ {y z : MvPolynomial ι' K'}, (∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = y) →
      (∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = z) → ∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = y * z := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P * Q, coeffsIn_mul hP hQ, map_mul _ _ _⟩
  have im_C : ∀ Q, CoeffsIn η.R Q → ∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = MvPolynomial.C (evalHom i v Q) :=
    fun Q hQ => ⟨_, coeffsIn_rename_inl e hQ, evalLeftVariables_rename_inl e i v Q⟩
  have im_X : ∀ a, ∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = MvPolynomial.X a := fun a => ⟨_, coeffsIn_X _, evalLeftVariables_X_inr e i v a⟩
  have im_pow : ∀ (y : MvPolynomial ι' K') (n : ℕ), (∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = y) →
      ∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = y ^ n := by
    intro y n hy
    induction n with
    | zero => exact ⟨1, coeffsIn_one, by rw [map_one, pow_zero]⟩
    | succ n ih => rw [pow_succ]; exact im_mul ih hy
  have im_prod : ∀ (s : Finset ι') (f : ι' → MvPolynomial ι' K'), (∀ a ∈ s, ∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = f a) →
      ∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = ∏ a ∈ s, f a := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, coeffsIn_one, by rw [map_one, Finset.prod_empty]⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact im_mul (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have im_mono : ∀ (d' : ι' →₀ ℕ) (Q : MvPolynomial ι K), CoeffsIn η.R Q →
      ∃ P, CoeffsIn η.R P ∧ evalLeftVariables e i v P = MvPolynomial.monomial d' (evalHom i v Q) := by
    intro d' Q hQ
    rw [MvPolynomial.monomial_eq]
    exact im_mul (im_C Q hQ) (im_prod _ _ fun a _ => im_pow _ _ (im_X a))
  have mC : ∀ (x : ι' →₀ ℕ) (a b : K'), MvPolynomial.monomial x a * MvPolynomial.C b =
      MvPolynomial.monomial x (a * b) := fun x a b => by
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_comm]
  have key : ∀ s : Finset (ι' →₀ ℕ), ∃ Qb, CoeffsIn η.R Qb ∧ IsUnitIn η'.R (evalHom i v Qb) ∧ ∃ P, CoeffsIn η.R P ∧
      evalLeftVariables e i v P = (∑ x ∈ s, MvPolynomial.monomial x (R.coeff x)) * MvPolynomial.C (evalHom i v Qb) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, coeffsIn_one, by rw [map_one]; exact isUnitIn_one, 0, fun _ => ?_, by simp⟩
      rw [MvPolynomial.coeff_zero_apply]
      exact η.R.zero_mem
    | insert x s hx ih =>
      obtain ⟨Qb, hQb, hub, P, hP, hPe⟩ := ih
      obtain ⟨α, hα, β, hβ, hu, hr⟩ := G1.2.1.2 _ (hR x)
      obtain ⟨Qα, hQα, hQα'⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hα
      obtain ⟨Q0, hQ0, hQ0'⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hβ
      replace hQα' : evalHom i v Qα = α := hQα'
      replace hQ0' : evalHom i v Q0 = β := hQ0'
      subst hQα' hQ0'
      refine ⟨Qb * Q0, coeffsIn_mul hQb hQ0, by rw [map_mul]; exact isUnitIn_mul hub hu, ?_⟩
      have h0 : evalHom i v Q0 ≠ 0 := hu.2.1
      have hs : evalHom i v Qα / evalHom i v Q0 * (evalHom i v Qb * evalHom i v Q0) = evalHom i v Qα * evalHom i v Qb := by field_simp
      have eq : (∑ y ∈ insert x s, MvPolynomial.monomial y (R.coeff y)) * MvPolynomial.C (evalHom i v (Qb * Q0)) =
          MvPolynomial.monomial x (evalHom i v (Qα * Qb)) + evalLeftVariables e i v P * MvPolynomial.C (evalHom i v Q0) := by
        rw [Finset.sum_insert hx, add_mul, map_mul (evalHom i v) Qb Q0, map_mul (evalHom i v) Qα Qb, mC, hr, hs, hPe,
          map_mul MvPolynomial.C (evalHom i v Qb) (evalHom i v Q0), mul_assoc]
      rw [eq]
      obtain ⟨P1, hP1, e1⟩ := im_mono x _ (coeffsIn_mul hQα hQb)
      obtain ⟨P2, hP2, e2⟩ := im_C Q0 hQ0
      exact ⟨P1 + P * P2, coeffsIn_add hP1 (coeffsIn_mul hP hP2), by rw [map_add, map_mul, e1, e2]⟩
  obtain ⟨Qb, hQb, hub, P, hP, hPe⟩ := key R.support
  exact ⟨Qb, hQb, hub, P, hP, by rw [hPe, ← MvPolynomial.as_sum]⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
