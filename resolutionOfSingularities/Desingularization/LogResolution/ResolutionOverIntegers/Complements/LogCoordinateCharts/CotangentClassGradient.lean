import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.JacobianMinorNorms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.DetSubmatrixAppendColumn
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.CotangentGradient
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPolynomial NNReal Matrix

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem coeff_single_one_algebraMap_mul {n : ℕ} (q : WittVector p O) (Φ : MvPowerSeries (Fin n) (WittVector p O)) (k : Fin n) :
    MvPowerSeries.coeff (Finsupp.single k 1)
        (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) q * Φ) =
      q * MvPowerSeries.coeff (Finsupp.single k 1) Φ := by
  rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C_mul]

theorem cotangentClass_congr (V : PerfectCompleteValuation p O) {n : ℕ} (Φ g G : MvPowerSeries (Fin n) (WittVector p O))
    (qg r : WittVector p O)
    (h0 : MvPowerSeries.constantCoeff Φ ≠ 0)
    (hg : MvPowerSeries.constantCoeff g = qg * MvPowerSeries.constantCoeff Φ)
    (hG : MvPowerSeries.constantCoeff G = r * MvPowerSeries.constantCoeff Φ)
    (hgG : g - G ∈ Ideal.span {Φ}) : cotangentClass V Φ g qg = cotangentClass V Φ G r := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.isDomain V
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 hgG
  have hc : MvPowerSeries.constantCoeff h = qg - r := by
    have e := congrArg MvPowerSeries.constantCoeff hh
    rw [map_mul, map_sub, hg, hG, ← sub_mul] at e
    exact mul_right_cancel₀ h0 e
  have hg' : g = G + h * Φ := by rw [hh]; ring
  funext k
  unfold cotangentClass
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hg']
  refine ⟨MvPowerSeries.coeff (Finsupp.single k 1) h, ?_⟩
  rw [map_sub, map_sub, map_add, coeff_single_one_algebraMap_mul, coeff_single_one_algebraMap_mul,
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.coeff_single_one_mul, hc]
  ring

theorem cotangentClass_zero (V : PerfectCompleteValuation p O) {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) :
    cotangentClass V Φ 0 0 = 0 := by
  funext k
  simp [cotangentClass]

theorem cotangentMatrix_mulVec_append_zero (V : PerfectCompleteValuation p O) {n N m : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin N → MvPowerSeries (Fin n) (WittVector p O)) (qE : Fin N → WittVector p O)
    (Tt : Fin m → MvPowerSeries (Fin n) (WittVector p O)) (qT : Fin m → WittVector p O)
    (u0 : WittVector p O) (u : Fin N → WittVector p O) (k : Fin n) :
    (cotangentMatrix V Φ E qE Tt qT *ᵥ Fin.append (Fin.cons (Ideal.Quotient.mk _ u0) (fun i => Ideal.Quotient.mk _ (u i))) 0) k =
      Ideal.Quotient.mk _ (-(MvPowerSeries.coeff (Finsupp.single k 1) Φ) * u0 +
        ∑ i, (MvPowerSeries.coeff (Finsupp.single k 1) (E i) - qE i * MvPowerSeries.coeff (Finsupp.single k 1) Φ) * u i) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_succ, cotangentMatrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, cotangentClass,
    map_add, map_mul, map_sum, map_sub, coeff_single_one_algebraMap_mul]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.CotangentGradient
