import Desingularization.LogResolution.AdditivePolynomials.CoefficientMatrix
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {g : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

noncomputable def transitionMatrix (hact : U.IsInducedAction g H σ) (hh : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖) :
    Matrix (Fin U.M) (Fin U.M) U.O :=
  (coeffMatrix U).map (twistedTaylor U (g : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1) * (coeffMatrixInv U).map U.taylor

variable (hact : U.IsInducedAction g H σ) (hh : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖)

lemma isLowerTriangular_transitionMatrix : IsLowerTriangular (transitionMatrix hact hh) := by
  intro a l hal
  rw [transitionMatrix, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp only [Matrix.map_apply]
  rcases lt_or_ge a m with h | h
  · rw [coeffMatrix_eq_zero_of_lt U h, map_zero, zero_mul]
  · rw [coeffMatrixInv_eq_zero_of_lt U (lt_of_le_of_lt h hal), map_zero, mul_zero]

lemma transitionMatrix_diag (a : Fin U.M) : (transitionMatrix hact hh a a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (g (U.A a a) / U.A a a) := by
  rw [transitionMatrix, Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [Matrix.map_apply]
    have hc := (U.diag a).1
    have e1 : coeffMatrix U a a = ⟨U.A a a, U.le₁ hc⟩ := rfl
    have e2 : coeffMatrixInv U a a = ⟨(U.A a a)⁻¹, U.le₁ (inv_mem hc)⟩ := by
      rw [coeffMatrixInv_diag, e1]; rfl
    rw [MulMemClass.coe_mul, e1, e2, twistedTaylor_of_mem_perfectSubfield _ hc, taylor_of_mem_perfectSubfield U _ (inv_mem hc), ← map_mul, div_eq_mul_inv]
    rfl
  · intro l _ hla
    simp only [Matrix.map_apply]
    rcases lt_or_gt_of_ne hla with h | h
    · rw [coeffMatrixInv_eq_zero_of_lt U h, map_zero, mul_zero]
    · rw [coeffMatrix_eq_zero_of_lt U h, map_zero, zero_mul]
  · simp

def coordAffine (U : FramedSeriesSetting k p η j) (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma coordAffine_eq_sum (a : Fin U.M) : coordAffine U a = ∑ l, subfieldToAffine U (coeffMatrix U a l) * ⟨η (U.h l), U.hL (U.h l)⟩ := by
  apply Subtype.ext
  show U.x a = _
  rw [U.x_eq a]
  simp [subfieldToAffine, coeffMatrix]

lemma map_generators_eq_sum_coordAffine (l : Fin U.M) :
    (⟨η (U.h l), U.hL (U.h l)⟩ : U.AA) = ∑ b, subfieldToAffine U (coeffMatrixInv U l b) * coordAffine U b := by
  apply Subtype.ext
  show η (U.h l) = _
  rw [map_generators_eq_sum_frame U l]
  simp [subfieldToAffine, coordAffine]

lemma apply_ofAdjoinRange_coordAffine (a : Fin U.M) : H (U.jA (coordAffine U a)) = ∑ l, U.jO (transitionMatrix hact hh a l) * U.jA (coordAffine U l) := by
  rw [coordAffine_eq_sum, map_sum, map_sum]
  simp_rw [map_mul, ofAdjoinRange_subfieldToAffine, apply_ofBoundedSeries_taylor hact hh, hact.2.1, map_generators_eq_sum_coordAffine, map_sum, map_mul, ofAdjoinRange_subfieldToAffine, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [transitionMatrix, Matrix.mul_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.map_apply, map_mul]
  ring

lemma hasIntegralCoeffs_transitionMatrix (a l : Fin U.M) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (transitionMatrix hact hh a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have key := U.orthO U.M (coordAffine U) (fun l => (U.aff.1 l).2) (fun c hc i => U.orth c hc i)
    (fun l => transitionMatrix hact hh a l) 1 zero_le_one
  have hn : ‖∑ l, U.jO (transitionMatrix hact hh a l) * U.jA (coordAffine U l)‖ ≤ 1 := by
    rw [← apply_ofAdjoinRange_coordAffine hact hh, hact.1]
    exact (norm_ofAdjoinRange_le U _).trans (U.aff.1 a).2
  exact hasIntegralCoeffs_of_supNorm_le_one ((U.O_eq _).1 (transitionMatrix hact hh a l).2) (key.1 hn l)

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
