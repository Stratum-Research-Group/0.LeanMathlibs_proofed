import Desingularization.LogResolution.AdditivePolynomials.IntegralCoefficientReduction
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma formalPartialDeriv_C_add (k : Fin j) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (C c + f) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_C, zero_add]

lemma jacobian_C_add (c : Fin j → P) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    jacobian (fun l => C (c l) + σ l) = Matrix.of fun l k => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (σ l) := by
  ext l k
  simp only [jacobian, Matrix.of_apply, formalPartialDeriv_C_add]

lemma formalPartialDeriv_X_matrix_eq_one : Matrix.of (fun l k => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
  classical
  ext l k
  rw [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Matrix.one_apply]
  by_cases h : l = k
  · subst h
    rw [pderiv_X_self, if_pos rfl]
  · rw [pderiv_X_of_ne h, if_neg h]
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma charP_coeffField : CharP U.K' p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (Subtype.ext (by simp))

lemma norm_constantCoeff_det_jacobian_taylor : ‖constantCoeff (jacobian fun l => (U.taylor (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det‖ = 1 := by
  simp_rw [U.taylor_baseCoords]
  rw [jacobian_C_add, formalPartialDeriv_X_matrix_eq_one, Matrix.det_one, map_one, norm_one]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
