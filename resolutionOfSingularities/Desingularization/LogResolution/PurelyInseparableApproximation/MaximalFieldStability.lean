import Desingularization.LogResolution.PurelyInseparableApproximation.SeparablePowerSpanning
import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma norm_digitMonomial_le_one (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a : ℕ} (D : Fin a → Fin j → Fin p) :
    ‖digitMonomial u D‖ ≤ 1 := by
  rw [digitMonomial, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
  rw [norm_pow, reducedMonomial, norm_prod]
  refine pow_le_one₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_isOrthonormalPBasis hu i)

lemma norm_wMonomial_le_one (hw : ∀ i, ‖w i‖ ≤ 1) {a : ℕ} (J : Fin m → Fin (p ^ a)) : ‖wMonomial w J‖ ≤ 1 := by
  rw [wMonomial, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw i)

end Desingularization.LogResolution.DeckTransformations.DigitMonomials
