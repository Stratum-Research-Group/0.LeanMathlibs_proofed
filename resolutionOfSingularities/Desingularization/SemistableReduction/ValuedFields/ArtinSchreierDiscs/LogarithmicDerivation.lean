import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateLevel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoefficientwiseLimit
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_add {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_neg {f : series j P} (hf : IntegralityCondition f) : IntegralityCondition (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma isIntegral_sub {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f - g) := by
  rw [sub_eq_add_neg]
  exact isIntegral_add hf (isIntegral_neg hg)

lemma isIntegral_zero : IntegralityCondition (0 : series j P) := fun I => by simp

variable (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (p : ℕ)

def orderIdealSubmodule (M : ℕ) : Subring (series j P) where
  carrier := {f | orderIdeal T i p M f}
  mul_mem' {a b} ha hb := ⟨IntegralSubstitution.isIntegral_mul ha.1 hb.1, mem_ker_mul i _ ha.2 hb.2⟩
  one_mem' := ⟨IntegralSubstitution.isIntegral_one, mem_ker_one i _⟩
  add_mem' {a b} ha hb := ⟨isIntegral_add ha.1 hb.1, mem_ker_add i _ ha.2 hb.2⟩
  zero_mem' := ⟨isIntegral_zero, by simpa using mem_ker_C (T := T) i (p ^ M) 0⟩
  neg_mem' {a} ha := ⟨isIntegral_neg ha.1, by simpa using mem_ker_sub i _ (mem_ker_C (T := T) i (p ^ M) 0) ha.2⟩

noncomputable def logDerivative (M : ℕ) (κ : P) : series j P →+ series j P where
  toFun x := κ⁻¹ • divisor T i (p ^ M) x
  map_zero' := by simp [partialDeriv_zero]
  map_add' x y := by simp [partialDeriv_add, smul_add]

lemma derivation_apply (M : ℕ) (κ : P) (x : series j P) : logDerivative T i p M κ x = κ⁻¹ • divisor T i (p ^ M) x := rfl

variable {T i p}
variable [Fact p.Prime] [CharP P p] [Infinite P] {β : Fin j → series j P}

lemma derivation_mem (M : ℕ) (κ : P) (hT : IsBoundedTaylorSeries β T) (hu : ∀ T', IsBoundedTaylorSeries β T' → T' = T)
    (hbd : ∀ f, orderIdeal T i p M f → ∀ I, ‖coeff I (divisor T i (p ^ M) f)‖ ≤ ‖κ‖) (x : series j P)
    (hx : x ∈ orderIdealSubmodule T i p M) : logDerivative T i p M κ x ∈ orderIdealSubmodule T i p M := by
  refine ⟨fun I => ?_, mem_ker_smul i _ _ (mem_ker_partialDeriv hT hu i M x hx.2)⟩
  rw [derivation_apply, coeff_smul, norm_mul, norm_inv]
  by_cases hκ : ‖κ‖ = 0
  · rw [hκ, inv_zero, zero_mul]
    exact zero_le_one
  · exact inv_mul_le_one_of_le₀ (hbd x hx I) (norm_nonneg _)

lemma derivation_leibniz (M : ℕ) (κ : P) (hT : IsBoundedTaylorSeries β T) (x y : series j P) (hx : x ∈ orderIdealSubmodule T i p M)
    (hy : y ∈ orderIdealSubmodule T i p M) :
    logDerivative T i p M κ (x * y) = logDerivative T i p M κ x * y + x * logDerivative T i p M κ y := by
  have hp := (Fact.out : p.Prime)
  rw [derivation_apply, derivation_apply, derivation_apply, partialDeriv_leibniz hT.1 i _ (pow_pos hp.pos M) hx.2 hy.2, smul_add,
    smul_mul_assoc, mul_smul_comm]

lemma iterate_derivation (M : ℕ) (κ : P) (hT : IsBoundedTaylorSeries β T) (hu : ∀ T', IsBoundedTaylorSeries β T' → T' = T) (k : ℕ)
    (x : series j P) : (logDerivative T i p M κ)^[k] x = κ⁻¹ ^ k • (divisor T i (p ^ M))^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', derivation_apply, partialDeriv_smul,
      smul_smul, pow_succ, mul_comm]

lemma iterate_derivation_char (M : ℕ) (κ : P) (hT : IsBoundedTaylorSeries β T) (hu : ∀ T', IsBoundedTaylorSeries β T' → T' = T)
    (x : series j P) :
    (logDerivative T i p M κ)^[p] x = 0 := by
  rw [iterate_derivation M κ hT hu, partialDeriv_iterate_char hT hu, smul_zero]
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
