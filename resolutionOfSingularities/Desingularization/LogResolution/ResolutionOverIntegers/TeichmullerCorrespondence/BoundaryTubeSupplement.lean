import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubeSupplement
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.toFun_algebraMap_eq_v_algebraMap {kf Kf : Type u} [Field kf] [Field Kf] [Algebra kf Kf] [Algebra kf O] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kf Kf) (a : kf) : w.v (algebraMap kf Kf a) = (V.v (algebraMap kf O a) : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    have h0 : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)
    simp [h0]
  · have hx := w.R.algebraMap_mem a
    have hy := w.R.algebraMap_mem a⁻¹
    have hm := w.mul _ hx _ hy
    rw [← map_mul, mul_inv_cancel₀ ha, map_one, w.one] at hm
    have t1 := w.triv a
    have t2 := w.triv a⁻¹
    have hw1 : w.v (algebraMap kf Kf a) = 1 := by
      rcases t1.lt_or_eq with h | h
      · nlinarith [mul_le_mul_of_nonneg_left t2 (w.nonneg (algebraMap kf Kf a))]
      · exact h
    have hv := congrArg V.v (show algebraMap kf O a * algebraMap kf O a⁻¹ = 1 by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one])
    rw [map_mul, map_one] at hv
    have u1 := V.le_one (algebraMap kf O a)
    have u2 := V.le_one (algebraMap kf O a⁻¹)
    have hV1 : V.v (algebraMap kf O a) = 1 := by
      rcases u1.lt_or_eq with h | h
      · exfalso
        have : V.v (algebraMap kf O a) * V.v (algebraMap kf O a⁻¹) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right (by simp) u2) h
        rw [hv] at this; exact lt_irrefl _ this
      · exact h
    rw [hw1, hV1]; simp
end

section

end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_natCast_p_eq_untiltUniformizer_mul (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) : ∃ z : D.R, ((p : ℕ) : K) = ((D.πR : D.R) : K) * (z : K) := by
  set X : D.S := ∏ i, D.C.coord i ^ D.C.α i with hX
  have hFF : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) (D.C.equation p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hp : D.ι (p : D.R) = Ideal.Quotient.mk (Ideal.span {D.C.equation p}) (X * D.C.g) := by
    rw [map_natCast]
    have : D.C.equation p = (p : D.S) - X * D.C.g := rfl
    rw [this, map_sub, sub_eq_zero, map_natCast] at hFF
    exact hFF
  obtain ⟨x, y, hxy⟩ := (D.modπ 1).1 D.C.g
  have e1 : D.ι ((p : D.R) - D.πR * x) = Ideal.Quotient.mk _ (X ^ 1 * (X * y)) := by
    rw [map_sub, map_mul, hp, D.hπ, ← hX]
    have : D.ι x = Ideal.Quotient.mk _ D.C.g - Ideal.Quotient.mk _ (X ^ 1 * y) := by rw [← hxy]; ring
    rw [this]; simp only [map_mul, map_pow]; ring
  obtain ⟨z, hz⟩ := (D.modπ 1).2 _ ⟨X * y, e1⟩
  refine ⟨x + z, ?_⟩
  have : (p : D.R) = D.πR * (x + z) := by rw [pow_one] at hz; linear_combination hz
  have := congrArg (fun r : D.R => (r : K)) this
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.hasSameCenter_self (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (j : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j := by
  intro s
  rw [sub_self, map_zero, map_zero]
  exact zero_lt_one
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubeSupplement
