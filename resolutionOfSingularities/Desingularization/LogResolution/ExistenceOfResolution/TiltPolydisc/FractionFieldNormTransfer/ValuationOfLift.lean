import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.untiltNorm_congr_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  have : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := fun c => by
    rw [Ideal.span_insert, Ideal.span_insert, h]
  simp_rw [this]

private theorem untiltNorm_prod (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*}
    (s : Finset ι) (f : ι → WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f i) := by
  classical
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction s using Finset.induction_on with
  | empty => simp [hunit 1 isUnit_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, ih]

private theorem untiltNorm_pow (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O)
    (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ^ n := by
  have := untiltNorm_prod V hξ (Finset.range n) (fun _ => x)
  simpa using this

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (j : D.S →+* WittVector p O)
    (h : D.IsChartLiftOf V P j) (x : D.R) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ι x) :
    P.seminorm (x : K) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j s) : ℝ) := by
  obtain ⟨hR, -, -, -, hspan, hη⟩ := h
  obtain ⟨h1, -, -, -, -, h6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (hR x), hη x s hs, h6, h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.untiltNorm_congr_span V hspan]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_uniformizer (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (j : D.S →+* WittVector p O)
    (h : D.IsChartLiftOf V P j) :
    P.seminorm ((D.πR : D.R) : K) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ∧
    0 < (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ∧
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) < 1 := by
  have hv := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P j h D.πR (∏ i, D.C.coord i ^ D.C.α i) D.hπ.symm
  refine ⟨hv, ?_⟩
  obtain ⟨-, -, ⟨τ₀, hw, hne, hlt⟩, hd, -, -⟩ := h
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (∏ i, τ₀ i ^ D.C.α i) := by
    obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
    rw [map_prod, untiltNorm_prod V hd, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, untiltNorm_pow V hd, map_pow]
    by_cases hi : i ∈ D.C.xs
    · obtain ⟨w, hwu, hjw⟩ := hw i hi
      rw [hjw, hmul, hT, hunit w hwu, mul_one]
    · rw [D.C.α_zero i hi, pow_zero, pow_zero]
  rw [key]
  have hne' : V.v (∏ i, τ₀ i ^ D.C.α i) ≠ 0 := fun h0 => hne (V.eq_zero _ h0)
  refine ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne'), ?_⟩
  exact_mod_cast hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (j : D.S →+* WittVector p O)
    (h : D.IsChartLiftOf V P j) (x : D.R) : P.seminorm (x : K) ≤ 1 := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P j h x s hs]
  obtain ⟨-, -, -, hd, -, -⟩ := h
  obtain ⟨-, -, -, -, -, h6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  exact_mod_cast h6 (j s)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
