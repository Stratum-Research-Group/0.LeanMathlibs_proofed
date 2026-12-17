import Desingularization.LogResolution.PurelyInseparableApproximation.SeparablePowerIndependence
import Desingularization.LogResolution.PurelyInseparableApproximation.NormOneTateRepresentation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {m p : ℕ} [hp : Fact p.Prime]

noncomputable def multiIndexOfDigits (J : Fin m → Fin p) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => (J k : ℕ)

lemma multiIndexOfDigits_apply (J : Fin m → Fin p) (k : Fin m) : multiIndexOfDigits J k = J k := rfl

noncomputable def remAddSmulEquiv : (Fin m → Fin p) × (Fin m →₀ ℕ) ≃ (Fin m →₀ ℕ) where
  toFun x := multiIndexOfDigits x.1 + p • x.2
  invFun N := (fun k => ⟨N k % p, Nat.mod_lt _ hp.out.pos⟩, Finsupp.mapRange (· / p) (Nat.zero_div p) N)
  left_inv x := by
    obtain ⟨J, N⟩ := x
    have hJ : ∀ k, (J k : ℕ) < p := fun k => (J k).2
    ext k
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, multiIndexOfDigits_apply]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hJ k)]
    · simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, multiIndexOfDigits_apply]
      rw [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (hJ k), zero_add]
  right_inv N := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, multiIndexOfDigits_apply,
      Finsupp.mapRange_apply]
    exact Nat.mod_add_div _ _

lemma remAddSmulEquiv_apply (J : Fin m → Fin p) (N : Fin m →₀ ℕ) : remAddSmulEquiv (J, N) = multiIndexOfDigits J + p • N := rfl

end

section
variable {E : Type u} [NormedField E] {m : ℕ}

lemma monomialEval_nsmul (w : Fin m → E) (n : ℕ) (N : Fin m →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (n • N) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w N ^ n := by
  induction n with
  | zero => simp [zero_nsmul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  | succ n ih => rw [succ_nsmul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, ih, pow_succ]

lemma monomialEval_multiIndexOfDigits {p : ℕ} (w : Fin m → E) (J : Fin m → Fin p) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (multiIndexOfDigits J) = ∏ k, w k ^ (J k : ℕ) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_fintype _ _ (fun k => pow_zero _)]
  rfl

end

end Desingularization.LogResolution.DeckTransformations.TateSubring
