import Desingularization.LogResolution.ContractionFlows.LevelDataExistence
import Desingularization.LogResolution.ContractionFlows.CoeffwiseLimit
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_add_polydiscSeries {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffNormLeOne_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma coeffNormLeOne_sub_polydiscSeries {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f - g) := by
  rw [sub_eq_add_neg]
  exact coeffNormLeOne_add_polydiscSeries hf (coeffNormLeOne_neg hg)

lemma coeffNormLeOne_zero : CoeffNormLeOne (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by simp

variable (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ)

def integralOfLevelSubring (M : ℕ) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | IsIntegralOfLevel T i p M f}
  mul_mem' {a b} ha hb := ⟨CoefficientNormSubstitution.coeffNormLeOne_mul ha.1 hb.1, isKilledByHasseDerivatives_mul i _ ha.2 hb.2⟩
  one_mem' := ⟨CoefficientNormSubstitution.coeffNormLeOne_one, isKilledByHasseDerivatives_one i _⟩
  add_mem' {a b} ha hb := ⟨coeffNormLeOne_add_polydiscSeries ha.1 hb.1, isKilledByHasseDerivatives_add i _ ha.2 hb.2⟩
  zero_mem' := ⟨coeffNormLeOne_zero, by simpa using isKilledByHasseDerivatives_C (T := T) i (p ^ M) 0⟩
  neg_mem' {a} ha := ⟨coeffNormLeOne_neg ha.1, by simpa using isKilledByHasseDerivatives_sub i _ (isKilledByHasseDerivatives_C (T := T) i (p ^ M) 0) ha.2⟩

noncomputable def normalizedHasseDerivPrimePow (M : ℕ) (κ : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+ Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun x := κ⁻¹ • hasseDerivAlong T i (p ^ M) x
  map_zero' := by simp [hasseDerivAlong_zero]
  map_add' x y := by simp [hasseDerivAlong_add, smul_add]

lemma normalizedHasseDerivPrimePow_apply (M : ℕ) (κ : P) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : normalizedHasseDerivPrimePow T i p M κ x = κ⁻¹ • hasseDerivAlong T i (p ^ M) x := rfl

variable {T i p}
variable [Fact p.Prime] [CharP P p] [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma normalizedHasseDerivPrimePow_mem (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (hu : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    (hbd : ∀ f, IsIntegralOfLevel T i p M f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ M) f)‖ ≤ ‖κ‖) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hx : x ∈ integralOfLevelSubring T i p M) : normalizedHasseDerivPrimePow T i p M κ x ∈ integralOfLevelSubring T i p M := by
  refine ⟨fun I => ?_, isKilledByHasseDerivatives_smul i _ _ (isKilledByHasseDerivatives_hasseDerivAlong hT hu i M x hx.2)⟩
  rw [normalizedHasseDerivPrimePow_apply, coeff_smul, norm_mul, norm_inv]
  by_cases hκ : ‖κ‖ = 0
  · rw [hκ, inv_zero, zero_mul]
    exact zero_le_one
  · exact inv_mul_le_one_of_le₀ (hbd x hx I) (norm_nonneg _)

lemma normalizedHasseDerivPrimePow_mul (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralOfLevelSubring T i p M)
    (hy : y ∈ integralOfLevelSubring T i p M) :
    normalizedHasseDerivPrimePow T i p M κ (x * y) = normalizedHasseDerivPrimePow T i p M κ x * y + x * normalizedHasseDerivPrimePow T i p M κ y := by
  have hp := (Fact.out : p.Prime)
  rw [normalizedHasseDerivPrimePow_apply, normalizedHasseDerivPrimePow_apply, normalizedHasseDerivPrimePow_apply, hasseDerivAlong_mul_of_isKilledByHasseDerivatives hT.1 i _ (pow_pos hp.pos M) hx.2 hy.2, smul_add,
    smul_mul_assoc, mul_smul_comm]

lemma iterate_normalizedHasseDerivPrimePow (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (hu : ∀ T', IsTaylorExpansionInCoords β T' → T' = T) (k : ℕ)
    (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (normalizedHasseDerivPrimePow T i p M κ)^[k] x = κ⁻¹ ^ k • (hasseDerivAlong T i (p ^ M))^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', normalizedHasseDerivPrimePow_apply, hasseDerivAlong_smul,
      smul_smul, pow_succ, mul_comm]

lemma iterate_char_normalizedHasseDerivPrimePow_eq_zero (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (hu : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    (normalizedHasseDerivPrimePow T i p M κ)^[p] x = 0 := by
  rw [iterate_normalizedHasseDerivPrimePow M κ hT hu, iterate_char_hasseDerivAlong_charPow_eq_zero hT hu, smul_zero]
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
