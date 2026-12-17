import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.TeichmullerLiftPairing
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.tilt_point_coordinate_ne_zero {n : ℕ} {S : Type u} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O)
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) (i : Fin n) (hi : i ∈ C.xs) : τ (C.coord i) ≠ 0 := by
  intro h0
  apply ht.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.untilt_norm_teichmuller_nu_pos {n : ℕ} {S : Type u} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O)
    (jτ : S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (i : Fin n) :
    0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jτ (C.logCoordOrOne i)) := by
  obtain ⟨hT, -, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  split_ifs with hi
  · rw [hj.2 i, hT]
    exact pos_iff_ne_zero.2 (fun h0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.tilt_point_coordinate_ne_zero V C τ ht i hi (V.eq_zero _ h0))
  · rw [map_one, hunit 1 isUnit_one]; exact one_pos

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [FaithfulSMul kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.paired_of_teichmuller_lift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hB5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc V Λ kb) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hMP : D.IsMatchedWithPolyCondition V T Tb)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j) (Pτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (jτ : D.S →+* WittVector p O)
    (hPτ : D.IsChartLiftOf V Pτ jτ) (τ : D.S →+* O) (hjτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ jτ) (htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ)
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition D.R T Pτ P ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition D.R T P Pτ := by
  obtain ⟨hTR, -, hTne, -, -, -, -, r₀, γ, I, hrI, hαγ, -, hpolyU, -⟩ := hMP
  obtain ⟨-, -, ⟨τ₀, hL⟩, hD, -, -⟩ := id hP
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hDτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jτ (D.C.equation p)) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n D.S D.C τ jτ htp hjτ).2
  obtain ⟨hsc, hdv⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation V D.n D.S hN hAC D.C j jτ τ₀ τ hL hD htp hjτ).1 hc
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist at hdv
  set g : ℝ≥0 := V.v (∏ l, τ (D.C.coord l) ^ γ l) with hg
  have hgu : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (D.C.equation p)) (jτ (∏ l, D.C.coord l ^ γ l)) = g := by
    have : jτ (∏ l, D.C.coord l ^ γ l) = WittVector.teichmuller p (∏ l, τ (D.C.coord l) ^ γ l) := by
      simp only [map_prod, map_pow, hjτ.2]
    rw [this, (hN _ hDτ).1]
  have hw : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) = g ^ r₀ := by
    rw [hg, ← map_pow, ← Finset.prod_pow]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hαγ l, pow_mul']
  have hw0 : 0 < V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0))
  have hw1 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) < 1 := htp.2
  have hg0 : 0 < g := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [hw, h, zero_pow (by omega)] at hw0
    exact lt_irrefl 0 hw0
  have hg1 : g < 1 := by
    by_contra hge
    push Not at hge
    rw [hw] at hw1
    exact absurd (one_le_pow₀ hge : 1 ≤ g ^ r₀) (not_le.2 hw1)
  let ρ : Fin D.n → ℝ := fun i => if i ∈ I then (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (D.C.equation p)) (jτ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1
  have hwρ : ∀ i, (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) : ℝ) < ρ i := by
    intro i
    simp only [ρ]
    split_ifs with hi
    · rw [hgu, hw]
      have h3 : 3 ≤ r₀ := by have := Finset.card_pos.2 ⟨i, hi⟩; omega
      exact_mod_cast pow_lt_self_of_lt_one₀ hg0 hg1 (by omega)
    · exact_mod_cast hw1
  have hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1 := by
    intro i
    simp only [ρ]
    split_ifs
    · rw [hgu]; exact ⟨by exact_mod_cast hg0, by exact_mod_cast hg1.le⟩
    · exact ⟨one_pos, le_rfl⟩
  have hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C jτ j ρ := by
    refine ⟨hsc, fun i => ?_⟩
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.untilt_norm_teichmuller_nu_pos V D.C τ jτ hjτ htp hD i
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (D.C.coord i) - jτ (D.C.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (jτ (D.C.logCoordOrOne i)) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) :=
      le_trans (Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (D.C.coord i) - jτ (D.C.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (jτ (D.C.logCoordOrOne i))) (Finset.mem_univ i)) hdv
    rw [div_le_iff₀ hb] at hle
    calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (D.C.coord i) - jτ (D.C.coord i)) : ℝ)
        ≤ (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) : ℝ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (jτ (D.C.logCoordOrOne i)) := by exact_mod_cast hle
      _ < ρ i * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (jτ (D.C.logCoordOrOne i)) :=
          mul_lt_mul_of_pos_right (hwρ i) (by exact_mod_cast hb)
  exact hB5 hAC K Kb D T ρ Pτ jτ hch hTR hTne hPτ hρ
    (fun Q j' hQ hQin => hpolyU Pτ Q jτ j' hPτ hQ hQin) P j hP hin

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.TeichmullerLiftPairing
