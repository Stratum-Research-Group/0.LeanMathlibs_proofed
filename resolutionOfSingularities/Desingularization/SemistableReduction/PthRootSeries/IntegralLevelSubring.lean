import Desingularization.SemistableReduction.PthRootSeries.LevelCoordinatesExistence
import Desingularization.SemistableReduction.PthRootSeries.DegreewiseLimit
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffsNormLeOne_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffsNormLeOne_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma coeffsNormLeOne_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f - g) := by
  rw [sub_eq_add_neg]
  exact coeffsNormLeOne_add hf (coeffsNormLeOne_neg hg)

lemma coeffsNormLeOne_zero : CoeffsNormLeOne (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by simp

variable (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ)

def integralLevelSubring (M : ℕ) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | IsIntegralInLevel T i p M f}
  mul_mem' {a b} ha hb := ⟨CoeffsNormLeOneSubstitution.coeffsNormLeOne_mul ha.1 hb.1, isKilledByHasseDerivs_mul i _ ha.2 hb.2⟩
  one_mem' := ⟨CoeffsNormLeOneSubstitution.coeffsNormLeOne_one, isKilledByHasseDerivs_one i _⟩
  add_mem' {a b} ha hb := ⟨coeffsNormLeOne_add ha.1 hb.1, isKilledByHasseDerivs_add i _ ha.2 hb.2⟩
  zero_mem' := ⟨coeffsNormLeOne_zero, by simpa using isKilledByHasseDerivs_C (T := T) i (p ^ M) 0⟩
  neg_mem' {a} ha := ⟨coeffsNormLeOne_neg ha.1, by simpa using isKilledByHasseDerivs_sub i _ (isKilledByHasseDerivs_C (T := T) i (p ^ M) 0) ha.2⟩

noncomputable def normalizedIterDeriv (M : ℕ) (κ : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+ Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun x := κ⁻¹ • hasseDerivAlong T i (p ^ M) x
  map_zero' := by simp [hasseDerivAlong_map_zero]
  map_add' x y := by simp [hasseDerivAlong_add, smul_add]

lemma normalizedIterDeriv_apply (M : ℕ) (κ : P) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : normalizedIterDeriv T i p M κ x = κ⁻¹ • hasseDerivAlong T i (p ^ M) x := rfl

variable {T i p}
variable [Fact p.Prime] [CharP P p] [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma normalizedIterDeriv_mem_integralLevelSubring (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (hu : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    (hbd : ∀ f, IsIntegralInLevel T i p M f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ M) f)‖ ≤ ‖κ‖) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hx : x ∈ integralLevelSubring T i p M) : normalizedIterDeriv T i p M κ x ∈ integralLevelSubring T i p M := by
  refine ⟨fun I => ?_, isKilledByHasseDerivs_smul i _ _ (isKilledByHasseDerivs_hasseDerivAlong hT hu i M x hx.2)⟩
  rw [normalizedIterDeriv_apply, coeff_smul, norm_mul, norm_inv]
  by_cases hκ : ‖κ‖ = 0
  · rw [hκ, inv_zero, zero_mul]
    exact zero_le_one
  · exact inv_mul_le_one_of_le₀ (hbd x hx I) (norm_nonneg _)

lemma normalizedIterDeriv_mul (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralLevelSubring T i p M)
    (hy : y ∈ integralLevelSubring T i p M) :
    normalizedIterDeriv T i p M κ (x * y) = normalizedIterDeriv T i p M κ x * y + x * normalizedIterDeriv T i p M κ y := by
  have hp := (Fact.out : p.Prime)
  rw [normalizedIterDeriv_apply, normalizedIterDeriv_apply, normalizedIterDeriv_apply, hasseDerivAlong_mul_of_isKilledByHasseDerivs hT.1 i _ (pow_pos hp.pos M) hx.2 hy.2, smul_add,
    smul_mul_assoc, mul_smul_comm]

lemma normalizedIterDeriv_iterate (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (hu : ∀ T', IsTaylorExpansionInCoords β T' → T' = T) (k : ℕ)
    (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (normalizedIterDeriv T i p M κ)^[k] x = κ⁻¹ ^ k • (hasseDerivAlong T i (p ^ M))^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', normalizedIterDeriv_apply, hasseDerivAlong_smul,
      smul_smul, pow_succ, mul_comm]

lemma normalizedIterDeriv_iterate_p_eq_zero (M : ℕ) (κ : P) (hT : IsTaylorExpansionInCoords β T) (hu : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    (normalizedIterDeriv T i p M κ)^[p] x = 0 := by
  rw [normalizedIterDeriv_iterate M κ hT hu, iterate_char_hasseDerivAlong_char_pow_eq_zero hT hu, smul_zero]
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
