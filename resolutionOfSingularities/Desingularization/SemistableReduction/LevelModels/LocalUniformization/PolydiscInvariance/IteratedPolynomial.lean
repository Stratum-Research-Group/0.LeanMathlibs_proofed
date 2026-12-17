import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FormalGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'')

noncomputable def leftExponent (m : ι'' →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain (e ∘ Sum.inl) m ((e.injective.comp Sum.inl_injective).injOn)

noncomputable def rightExponent (m : ι'' →₀ ℕ) : ι' →₀ ℕ :=
  Finsupp.comapDomain (e ∘ Sum.inr) m ((e.injective.comp Sum.inr_injective).injOn)

noncomputable def joinExponents (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) : ι'' →₀ ℕ := Finsupp.equivMapDomain e (Finsupp.sumElim d d')

theorem leftExponent_apply (m : ι'' →₀ ℕ) (a : ι) : leftExponent e m a = m (e (Sum.inl a)) := by
  unfold leftExponent; rw [Finsupp.comapDomain_apply]; rfl

theorem rightExponent_apply (m : ι'' →₀ ℕ) (a : ι') : rightExponent e m a = m (e (Sum.inr a)) := by
  unfold rightExponent; rw [Finsupp.comapDomain_apply]; rfl

theorem joinExponents_apply (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) (b : ι'') : joinExponents e d d' b = Sum.elim d d' (e.symm b) := by
  unfold joinExponents; rw [Finsupp.equivMapDomain_apply, Finsupp.sumElim_apply]

theorem joinExponents_leftExponent_rightExponent (m : ι'' →₀ ℕ) : joinExponents e (leftExponent e m) (rightExponent e m) = m := by
  ext b; rw [joinExponents_apply]; obtain ⟨s, rfl⟩ := e.surjective b; rw [e.symm_apply_apply]
  cases s with
  | inl a => exact leftExponent_apply e m a
  | inr a => exact rightExponent_apply e m a

theorem leftExponent_joinExponents (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) : leftExponent e (joinExponents e d d') = d := by
  ext a; rw [leftExponent_apply, joinExponents_apply, e.symm_apply_apply]; rfl

theorem rightExponent_joinExponents (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) : rightExponent e (joinExponents e d d') = d' := by
  ext a; rw [rightExponent_apply, joinExponents_apply, e.symm_apply_apply]; rfl

theorem leftExponent_add (m m' : ι'' →₀ ℕ) : leftExponent e (m + m') = leftExponent e m + leftExponent e m' := by
  ext a; simp [leftExponent_apply]

theorem rightExponent_add (m m' : ι'' →₀ ℕ) : rightExponent e (m + m') = rightExponent e m + rightExponent e m' := by
  ext a; simp [rightExponent_apply]

theorem leftExponent_zero : leftExponent e (0 : ι'' →₀ ℕ) = 0 := by ext a; simp [leftExponent_apply]

theorem rightExponent_zero : rightExponent e (0 : ι'' →₀ ℕ) = 0 := by ext a; simp [rightExponent_apply]

theorem leftExponent_single_inl (a : ι) (n : ℕ) : leftExponent e (Finsupp.single (e (Sum.inl a)) n) = Finsupp.single a n := by
  classical
  ext x; simp [leftExponent_apply, Finsupp.single_apply]

theorem rightExponent_single_inl (a : ι) (n : ℕ) : rightExponent e (Finsupp.single (e (Sum.inl a)) n) = 0 := by
  classical
  ext x; simp [rightExponent_apply, Finsupp.single_apply]

theorem leftExponent_single_inr (a : ι') (n : ℕ) : leftExponent e (Finsupp.single (e (Sum.inr a)) n) = 0 := by
  classical
  ext x; simp [leftExponent_apply, Finsupp.single_apply]

theorem rightExponent_single_inr (a : ι') (n : ℕ) : rightExponent e (Finsupp.single (e (Sum.inr a)) n) = Finsupp.single a n := by
  classical
  ext x; simp [rightExponent_apply, Finsupp.single_apply]

theorem radiusPow_eq_mul_leftExponent_rightExponent (c : ι'' → ℝ) (m : ι'' →₀ ℕ) :
    radiusPow c m = radiusPow (fun a => c (e (Sum.inl a))) (leftExponent e m) * radiusPow (fun a => c (e (Sum.inr a))) (rightExponent e m) := by
  induction m using Finsupp.induction_linear with
  | zero => rw [leftExponent_zero, rightExponent_zero, radiusPow_zero, radiusPow_zero, radiusPow_zero, mul_one]
  | add f g hf hg => rw [radiusPow_add, leftExponent_add, rightExponent_add, radiusPow_add, radiusPow_add, hf, hg]; ring
  | single b n =>
    obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a => rw [leftExponent_single_inl, rightExponent_single_inl, radiusPow_single, radiusPow_single, radiusPow_zero, mul_one]
    | inr a => rw [leftExponent_single_inr, rightExponent_single_inr, radiusPow_single, radiusPow_single, radiusPow_zero, one_mul]

variable (K : Type u) [Field K]

noncomputable def toIterPolynomial : MvPolynomial ι'' K →+* MvPolynomial ι' (MvPolynomial ι K) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun b => Sum.elim (fun a => MvPolynomial.C (MvPolynomial.X a)) MvPolynomial.X (e.symm b))

theorem toIterPolynomial_monomial_one (m : ι'' →₀ ℕ) :
    toIterPolynomial e K (MvPolynomial.monomial m 1) = MvPolynomial.monomial (rightExponent e m) (MvPolynomial.monomial (leftExponent e m) 1) := by
  induction m using Finsupp.induction_linear with
  | zero => rw [leftExponent_zero, rightExponent_zero]; simp
  | add f g hf hg =>
    have h1 : (MvPolynomial.monomial (f + g) (1 : K)) = MvPolynomial.monomial f 1 * MvPolynomial.monomial g 1 := by
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [h1, map_mul, hf, hg, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, leftExponent_add, rightExponent_add]
  | single b n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a =>
      rw [leftExponent_single_inl, rightExponent_single_inl, ← MvPolynomial.X_pow_eq_monomial]
      simp [toIterPolynomial]
    | inr a =>
      rw [leftExponent_single_inr, rightExponent_single_inr, ← MvPolynomial.C_apply, map_one, ← MvPolynomial.X_pow_eq_monomial]
      simp [toIterPolynomial]

theorem toIterPolynomial_monomial (m : ι'' →₀ ℕ) (r : K) :
    toIterPolynomial e K (MvPolynomial.monomial m r) = MvPolynomial.monomial (rightExponent e m) (MvPolynomial.monomial (leftExponent e m) r) := by
  have h1 : MvPolynomial.monomial m r = MvPolynomial.C r * MvPolynomial.monomial m (1 : K) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, map_mul, toIterPolynomial_monomial_one]
  simp only [toIterPolynomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
  rw [MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]

theorem coeff_coeff_toIterPolynomial (P : MvPolynomial ι'' K) (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) :
    MvPolynomial.coeff d (MvPolynomial.coeff d' (toIterPolynomial e K P)) = MvPolynomial.coeff (joinExponents e d d') P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have key : (m = joinExponents e d d') ↔ (leftExponent e m = d ∧ rightExponent e m = d') :=
      ⟨by rintro rfl; exact ⟨leftExponent_joinExponents e d d', rightExponent_joinExponents e d d'⟩, by rintro ⟨rfl, rfl⟩; exact (joinExponents_leftExponent_rightExponent e m).symm⟩
    rw [toIterPolynomial_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h2 : rightExponent e m = d'
    · rw [if_pos h2, MvPolynomial.coeff_monomial]
      by_cases h1 : leftExponent e m = d
      · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
      · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
    · rw [if_neg h2, MvPolynomial.coeff_zero_apply, if_neg (fun h => h2 (key.1 h).2)]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq, MvPolynomial.coeff_add_apply]

theorem toIterPolynomial_injective : Function.Injective (toIterPolynomial e K) := by
  rw [injective_iff_map_eq_zero]
  intro P hP; ext m
  have := coeff_coeff_toIterPolynomial e K P (leftExponent e m) (rightExponent e m)
  rw [hP, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_zero_apply, joinExponents_leftExponent_rightExponent] at this
  rw [MvPolynomial.coeff_zero_apply]; exact this.symm

theorem toIterPolynomial_rename_inl (Q : MvPolynomial ι K) : toIterPolynomial e K (MvPolynomial.rename (e ∘ Sum.inl) Q) = MvPolynomial.C Q := by
  have : (toIterPolynomial e K).comp (MvPolynomial.rename (e ∘ Sum.inl)).toRingHom = MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [toIterPolynomial]
    · intro a; simp [toIterPolynomial]
  exact congrArg (fun g => g Q) this

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
