import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalPBasis.CompleteWoundSetting
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.SphericallyCompleteFields.BinomialChangeOfCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations MvPowerSeries

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.BinomialCoordinateChange

lemma supNorm_C {σ : Type} {E : Type u} [NormedField E] (c : E) : Desingularization.NonarchimedeanAnalysis.supNorm (C c : MvPowerSeries σ E) = ‖c‖ := by
  classical
  have hle : ∀ I : σ →₀ ℕ, ‖coeff I (C c : MvPowerSeries σ E)‖ ≤ ‖c‖ := by
    intro I
    rw [coeff_C]
    split_ifs <;> simp
  have hb : BddAbove (Set.range fun I : σ →₀ ℕ => ‖coeff I (C c : MvPowerSeries σ E)‖) := by
    refine ⟨‖c‖, ?_⟩
    rintro _ ⟨I, rfl⟩
    exact hle I
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  apply le_antisymm
  · apply ciSup_le
    intro I
    exact hle I
  · have := le_ciSup hb 0
    simpa [coeff_C] using this

lemma valuation_term_le_sum_of_isGradedPBasis {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K NNReal} {p n j : ℕ}
    {t : Fin n → K} (hg : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t j) (hj : j ≤ n) (a : (Fin j → Fin p) → K) (J : Fin j → Fin p) :
    v ((∏ m, t (Fin.castLE hj m) ^ (J m : ℕ)) * a J ^ p) ≤
      v (∑ I, (∏ m, t (Fin.castLE hj m) ^ (I m : ℕ)) * a I ^ p) := by
  let eB : Fin j ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n j :=
    { toFun := fun m => ⟨Fin.castLE hj m, m.2⟩
      invFun := fun b => ⟨b.1.1, b.2⟩
      left_inv := fun m => rfl
      right_inv := fun b => rfl }
  let E2 : (Fin j → Fin p) ≃ (Desingularization.NonarchimedeanAnalysis.FinBelow n j → Fin p) := eB.arrowCongr (Equiv.refl _)
  have key : ∀ I : Fin j → Fin p, ∏ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ^ ((E2 I m : Fin p) : ℕ) =
      ∏ m, t (Fin.castLE hj m) ^ (I m : ℕ) := by
    intro I
    rw [← Equiv.prod_comp eB]
    rfl
  have h := hg.1 (fun I' => a (E2.symm I')) (E2 J)
  simp only [Equiv.symm_apply_apply, key] at h
  rw [← Equiv.sum_comp E2] at h
  simpa only [Equiv.symm_apply_apply, key] using h

end Desingularization.LogResolution.AdditivePolynomials.BinomialCoordinateChange
