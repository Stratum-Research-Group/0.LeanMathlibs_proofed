import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
section
open NNReal
universe u

section

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_v_eq_max_v_of_sub_eq_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {a b e y : O} {r : ℝ≥0} (hab : a - b = e * y) (he : V.v e ≤ r) :
    max (V.v a) r = max (V.v b) r := by
  have hd : V.v (a - b) ≤ r := by
    rw [hab, map_mul]
    exact le_trans (mul_le_of_le_one_right zero_le (V.le_one y)) he
  have hd' : V.v (b - a) ≤ r := by rw [← neg_sub, Valuation.map_neg]; exact hd
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc V.v a = V.v (b + (a - b)) := by rw [add_sub_cancel]
      _ ≤ max (V.v b) (V.v (a - b)) := V.v.map_add _ _
      _ ≤ max (V.v b) r := max_le_max le_rfl hd
  · refine max_le ?_ (le_max_right _ _)
    calc V.v b = V.v (a + (b - a)) := by rw [add_sub_cancel]
      _ ≤ max (V.v a) (V.v (b - a)) := V.v.map_add _ _
      _ ≤ max (V.v a) r := max_le_max le_rfl hd'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.nontrivial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Nontrivial O := by
  have _ := V
  exact CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.fractionFieldNorm_algebraMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (c : O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (algebraMap O (FractionRing O) c) = V.v c := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.nontrivial V
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)
  rw [← map_mul] at hs
  have h := (IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))) hs
  have hd : V.v ((IsLocalization.sec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)).2 : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm
  rw [← h, map_mul, mul_div_cancel_right₀ _ hd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_congr_of_span_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O}
    (hs : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ 0 = 0 := by
  apply le_antisymm _ zero_le
  exact csInf_le (OrderBot.bddBelow _) ⟨0, show (0 : WittVector p O) ∈
    Ideal.span ({WittVector.teichmuller p 0, ξ} : Set (WittVector p O)) from Ideal.zero_mem _,
    V.v.map_zero⟩

end

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.apply_eq_apply_of_mk_eq_mk (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τ : D.S →+* O) {s s' : D.S}
    (h : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) s = Ideal.Quotient.mk _ s') : τ s = τ s' := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have : τ s - τ s' = 0 := by
    rw [← map_sub, hz, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  exact sub_eq_zero.1 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.apply_baseRingHom_eq_algebraMap_of_isTeichmullerLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D) (τ : D.S →+* O)
    (hτ : ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ s = algebraMap kb O a)
    (jτ : D.S →+* WittVector p O) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ jτ) :
    ∀ a : Λ, jτ (D.algΛ a) = algebraMap Λ (WittVector p O) a := by
  have hcc : ∀ x, WittVector.constantCoeff (jτ x) = τ x := fun x => RingHom.congr_fun hT.1 x
  have := hRC.2.2 (jτ.comp D.algΛ) (algebraMap Λ (WittVector p O)) (by
    ext a
    simp only [RingHom.comp_apply]
    rw [hcc, hτ (red a) (D.algΛ a) (hRC.2.1 a).symm, hRC.1 a])
  exact fun a => RingHom.congr_fun this a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.seminorm_eq_untiltNorm_of_isChartLiftOf (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j) (f : D.R) (s : D.S)
    (hs : Ideal.Quotient.mk _ s = D.ι f) :
    P.seminorm (f : K) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j s) : ℝ) := by
  obtain ⟨h, -, -, -, hspan, hη⟩ := hP
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (h f), hη f s hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN P.dist,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V P.ξ hN P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_congr_of_span_eq V hspan.symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.seminorm_eq_v_of_isChartTiltOf (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) (x : D.Rb) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ιb x) :
    τP.seminorm (x : Kb) = (V.v (τ s) : ℝ) := by
  obtain ⟨h, -, -, hη⟩ := hτ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
  rw [dif_pos (h x), hη x s hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.fractionFieldNorm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.map_prod_coord_pow_eq_teichmuller_tiltUniformizer (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τ : D.S →+* O) (jτ : D.S →+* WittVector p O)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ jτ) :
    jτ (∏ i, D.C.coord i ^ D.C.α i) = WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow, hT.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.map_prod_coord_pow_eq_tiltUniformizer (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τ : D.S →+* O) :
    τ (∏ i, D.C.coord i ^ D.C.α i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.chartDist_self {n : ℕ} {S : Type u} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  apply le_antisymm _ zero_le
  refine Finset.sup_le fun i _ => ?_
  rw [sub_self, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_zero, zero_div]

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
