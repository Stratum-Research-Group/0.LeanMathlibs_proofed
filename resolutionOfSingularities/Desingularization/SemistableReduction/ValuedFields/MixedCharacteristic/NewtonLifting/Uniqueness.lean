import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.IteratedApproximation
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

variable {B : Type*} {V' : Type*} {R : Type*} [CommRing B] [CommRing V'] [CommRing R]
  [Algebra B V'] [Algebra B R]

theorem lift_unique_mod_pow (ϖ : B) (hΩ : ∀ x : Ω[V'⁄B], ϖ • x = 0)
    (hϖ : ∀ r : R, algebraMap B R ϖ * r = 0 → r = 0) (e : R) (F F' : V' →ₐ[B] R)
    (h : ∀ x, F x - F' x ∈ Ideal.span {algebraMap B R ϖ * e}) (x : V') :
    F x - F' x ∈ Ideal.span {algebraMap B R ϖ * e ^ 2} := by
  set w := algebraMap B R ϖ with hw
  let _ : Algebra V' R := F.toRingHom.toAlgebra
  have : IsScalarTower B V' R := IsScalarTower.of_algebraMap_eq (fun b => (F.commutes b).symm)
  let J : Ideal R := Ideal.span {(w * e) ^ 2}
  have hsm : ∀ (a : V') (r : R), a • (Ideal.Quotient.mk J r) = Ideal.Quotient.mk J (F a * r) :=
    fun a r => rfl
  let d : Derivation B V' (R ⧸ J) := Derivation.mk'
    ((Ideal.Quotient.mkₐ B J).toLinearMap ∘ₗ (F.toLinearMap - F'.toLinearMap)) (fun a b => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, hsm, map_mul]
      refine Ideal.Quotient.eq.2 ?_
      have h1 : (F a - F' a) * (F b - F' b) ∈ J := by
        have := Ideal.mul_mem_mul (h a) (h b)
        rwa [Ideal.span_singleton_mul_span_singleton, ← sq] at this
      have := neg_mem h1
      convert this using 1; ring)
  have hd : ∀ y, d y = Ideal.Quotient.mk J (F y - F' y) := fun y => rfl
  have h0 : ϖ • d x = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D d x, ← algebraMap_smul V' ϖ, ← map_smul,
      algebraMap_smul, hΩ, map_zero]
  have h1 : w * (F x - F' x) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← hd, ← h0, Algebra.smul_def]; rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
  have := hϖ (F x - F' x - a * (w * e ^ 2)) (by linear_combination -ha)
  exact Ideal.mem_span_singleton'.2 ⟨a, (sub_eq_zero.1 this).symm⟩

theorem lift_unique (ϖ : B) (hΩ : ∀ x : Ω[V'⁄B], ϖ • x = 0)
    (hϖ : ∀ r : R, algebraMap B R ϖ * r = 0 → r = 0) (ε : R) [IsHausdorff (Ideal.span {ε}) R]
    (F F' : V' →ₐ[B] R) (h : ∀ x, F x - F' x ∈ Ideal.span {algebraMap B R ϖ * ε}) : F = F' := by
  have hn : ∀ n x, F x - F' x ∈ Ideal.span {algebraMap B R ϖ * ε ^ 2 ^ n} := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro x
      have := lift_unique_mod_pow ϖ hΩ hϖ (ε ^ 2 ^ n) F F' ih x
      rwa [← pow_mul, ← pow_succ] at this
  ext x
  exact sub_eq_zero.1 (eq_zero_of_forall_mem ε _
    (fun n => span_le_of_le ε _ (Nat.lt_two_pow_self).le (hn n x)))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting
