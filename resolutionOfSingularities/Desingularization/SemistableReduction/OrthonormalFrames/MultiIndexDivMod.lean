import Desingularization.SemistableReduction.OrthonormalFrames.LinearIndependenceOfSeparablePowers
import Desingularization.SemistableReduction.OrthonormalFrames.TateDecompositionOfNormOne
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

section
variable {m p : ℕ} [hp : Fact p.Prime]

noncomputable def multiIndexOfFin (J : Fin m → Fin p) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => (J k : ℕ)

lemma multiIndexOfFin_apply (J : Fin m → Fin p) (k : Fin m) : multiIndexOfFin J k = J k := rfl

noncomputable def modAddMulEquiv : (Fin m → Fin p) × (Fin m →₀ ℕ) ≃ (Fin m →₀ ℕ) where
  toFun x := multiIndexOfFin x.1 + p • x.2
  invFun N := (fun k => ⟨N k % p, Nat.mod_lt _ hp.out.pos⟩, Finsupp.mapRange (· / p) (Nat.zero_div p) N)
  left_inv x := by
    obtain ⟨J, N⟩ := x
    have hJ : ∀ k, (J k : ℕ) < p := fun k => (J k).2
    ext k
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, multiIndexOfFin_apply]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hJ k)]
    · simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, multiIndexOfFin_apply]
      rw [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (hJ k), zero_add]
  right_inv N := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, multiIndexOfFin_apply,
      Finsupp.mapRange_apply]
    exact Nat.mod_add_div _ _

lemma modAddMulEquiv_apply (J : Fin m → Fin p) (N : Fin m →₀ ℕ) : modAddMulEquiv (J, N) = multiIndexOfFin J + p • N := rfl

end

section
variable {E : Type u} [NormedField E] {m : ℕ}

lemma monomial_nsmul (w : Fin m → E) (n : ℕ) (N : Fin m →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (n • N) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w N ^ n := by
  induction n with
  | zero => simp [zero_nsmul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  | succ n ih => rw [succ_nsmul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, ih, pow_succ]

lemma monomial_multiIndexOfFin {p : ℕ} (w : Fin m → E) (J : Fin m → Fin p) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (multiIndexOfFin J) = ∏ k, w k ^ (J k : ℕ) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_fintype _ _ (fun k => pow_zero _)]
  rfl

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
