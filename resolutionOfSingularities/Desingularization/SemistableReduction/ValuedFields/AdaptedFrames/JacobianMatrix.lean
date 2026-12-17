import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralReduction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma pderiv_C_add (k : Fin j) (c : P) (f : series j P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (C c + f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k f := by
  rw [pderiv_add, pderiv_eq, pderiv_C, zero_add]

lemma jacobianMatrix_shift (c : Fin j → P) (σ : Fin j → series j P) :
    jacobian (fun l => C (c l) + σ l) = Matrix.of fun l k => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (σ l) := by
  ext l k; simp only [jacobian, Matrix.of_apply, pderiv_C_add]

lemma jacobianMatrix_X : Matrix.of (fun l k => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing k (X l : series j P)) = 1 := by
  classical
  ext l k
  rw [Matrix.of_apply, pderiv_eq, Matrix.one_apply]
  by_cases h : l = k
  · subst h; rw [pderiv_X_self, if_pos rfl]
  · rw [pderiv_X_of_ne h, if_neg h]
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma charP_fieldExtension : CharP U.K' p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (Subtype.ext (by simp))

lemma jacobian_eq_taylor : ‖constantCoeff (jacobian fun l => (U.taylorExpansion (U.u l) : series j P)).det‖ = 1 := by
  simp_rw [U.taylorExpansion_unit]
  rw [jacobianMatrix_shift, jacobianMatrix_X, Matrix.det_one, map_one, norm_one]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
