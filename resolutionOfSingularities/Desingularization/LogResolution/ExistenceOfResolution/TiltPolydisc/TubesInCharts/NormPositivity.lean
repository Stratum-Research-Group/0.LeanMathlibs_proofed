import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.NormPositivity
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_prod (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*}
    (s : Finset ι) (f : ι → WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, (hN ξ hξ).2.1, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_pow (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O)
    (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ^ k := by
  induction k with
  | zero => simpa using (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | succ k ih => rw [pow_succ, (hN ξ hξ).2.1, ih, pow_succ]

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_pos (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb)
    (hC : D.Corresponds V P τP) : P.seminorm ((D.πR : D.R) : K) ≠ 0 := by
  obtain ⟨j, τ, hj, -, hc⟩ := hC
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (D.C.equation p)) := by obtain ⟨_, _, _, hd, _, _⟩ := hj; exact hd
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.seminorm_eq_untiltNorm_of_isChartLiftOf V hN D P j hj D.πR _ D.hπ.symm]
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ ≠ 0 := hc.1.1
  have hxl : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) < 1 := hc.1.2
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by
    rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_prod V hN hd, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_pow V hN hd, map_pow]
    by_cases hi : i ∈ D.C.xs
    · congr 1
      have hti : τ (D.C.coord i) ≠ 0 := by
        intro h0
        apply hx
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [h0]; exact zero_pow (by have := D.C.α_pos i hi; omega))
      have hvt : 0 < V.v (τ (D.C.coord i)) := pos_iff_ne_zero.2 fun h => hti (V.eq_zero _ h)
      have hE : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) * V.v (τ (D.C.coord i)) < V.v (τ (D.C.coord i)) :=
        mul_lt_of_lt_one_left hvt hxl
      have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_eq_of_untiltNorm_sub_le V hN hd (j (D.C.coord i)) (WittVector.teichmuller p (τ (D.C.coord i))) _
        (hc.2.1 i hi)
      rw [(hN _ hd).1, max_eq_left hE.le] at hm
      rcases le_total (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (D.C.coord i)))
          (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) * V.v (τ (D.C.coord i))) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hE.ne
      · rw [max_eq_left h] at hm; exact hm
    · rw [D.C.α_zero i hi, pow_zero, pow_zero]
  rw [key]
  exact_mod_cast fun h => hx (V.eq_zero _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.tiltNorm_pos (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb)
    (hC : D.Corresponds V P τP) : τP.seminorm ((D.πRb : D.Rb) : Kb) ≠ 0 := by
  obtain ⟨j, τ, -, hτ, hc⟩ := hC
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.seminorm_eq_v_of_isChartTiltOf V D τP τ hτ D.πRb _ D.hπb.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.map_prod_coord_pow_eq_tiltUniformizer D τ]
  exact_mod_cast fun h => hc.1.1 (V.eq_zero _ h)
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.NormPositivity
