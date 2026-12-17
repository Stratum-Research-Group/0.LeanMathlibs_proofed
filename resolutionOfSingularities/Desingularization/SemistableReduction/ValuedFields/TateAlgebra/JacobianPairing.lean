import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SeparatingElement
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AffineUnits
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {m p : ℕ} [hp : Fact p.Prime]

noncomputable def indexFun (J : Fin m → Fin p) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => (J k : ℕ)

lemma jacobian_apply (J : Fin m → Fin p) (k : Fin m) : indexFun J k = J k := rfl

noncomputable def pairing : (Fin m → Fin p) × (Fin m →₀ ℕ) ≃ (Fin m →₀ ℕ) where
  toFun x := indexFun x.1 + p • x.2
  invFun N := (fun k => ⟨N k % p, Nat.mod_lt _ hp.out.pos⟩, Finsupp.mapRange (· / p) (Nat.zero_div p) N)
  left_inv x := by
    obtain ⟨J, N⟩ := x
    have hJ : ∀ k, (J k : ℕ) < p := fun k => (J k).2
    ext k
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, jacobian_apply]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hJ k)]
    · simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, jacobian_apply]
      rw [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (hJ k), zero_add]
  right_inv N := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, jacobian_apply,
      Finsupp.mapRange_apply]
    exact Nat.mod_add_div _ _

lemma evalPairing_apply (J : Fin m → Fin p) (N : Fin m →₀ ℕ) : pairing (J, N) = indexFun J + p • N := rfl

end

section
variable {E : Type u} [NormedField E] {m : ℕ}

lemma monomial_nsmul (w : Fin m → E) (n : ℕ) (N : Fin m →₀ ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w (n • N) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w N ^ n := by
  induction n with
  | zero => simp [zero_nsmul, monomial_zero]
  | succ n ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

lemma monomial_jacobian {p : ℕ} (w : Fin m → E) (J : Fin m → Fin p) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w (indexFun J) = ∏ k, w k ^ (J k : ℕ) := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial
  rw [Finsupp.prod_fintype _ _ (fun k => pow_zero _)]
  rfl

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
