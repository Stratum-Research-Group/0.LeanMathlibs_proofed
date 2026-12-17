import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.QuotientToUntilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerDistinguishedElements
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.TiltEmbedding
set_option synthInstance.maxHeartbeats 400000

section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb)
  (A₀ : Subalgebra kb Kb) (hR : A₀ ≤ τP.R) (hv : ∀ x ∈ A₀, τP.seminorm x ≤ 1)

include hv in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq (x : A₀) : ∃ c : O, algebraMap O (FractionRing O) c = τP.η ⟨x, hR x.2⟩ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_of_fractionFieldNorm_le_one V
  have h := hv x x.2
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos (hR x.2)] at h
  exact_mod_cast h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.tiltEmbedding : A₀ →+* O where
  toFun x := Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv x)
  map_one' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by rw [Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv 1), map_one, ← τP.η.map_one]; rfl)
  map_mul' x y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by
    rw [map_mul, Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv _), Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv x),
      Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv y), ← map_mul]; rfl)
  map_zero' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by rw [Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv 0), map_zero, ← τP.η.map_zero]; rfl)
  map_add' x y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by
    rw [map_add, Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv _), Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv x),
      Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv y), ← map_add]; rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_tiltEmbedding (x : A₀) : algebraMap O (FractionRing O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.tiltEmbedding V τP A₀ hR hv x) = τP.η ⟨x, hR x.2⟩ :=
  Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_algebraMap_eq V τP A₀ hR hv x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_tiltEmbedding (x : A₀) : τP.seminorm (x : Kb) = (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.tiltEmbedding V τP A₀ hR hv x) : ℝ) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos (hR x.2)]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_tiltEmbedding V τP A₀ hR hv x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap]

end

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (z : Ideal S')
  [hz : (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).IsPrime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntiltOfUnits (hFz : C'.equation p ∈ z) (j : S' →+* WittVector p O)
    (hu : ∀ m, m ∉ z → IsUnit (Ideal.Quotient.mk (Ideal.span {j (C'.equation p)}) (j m))) :
    Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j (C'.equation p)) :=
  IsLocalization.lift (M := (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).primeCompl)
    (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.quotientToUntilt V C' j) (fun ⟨y, hy⟩ => by
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hm : m ∉ z := fun h => hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff _ z hFz m).2 h)
      exact hu m hm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntiltOfUnits_apply (hFz : C'.equation p ∈ z) (j : S' →+* WittVector p O)
    (hu : ∀ m, m ∉ z → IsUnit (Ideal.Quotient.mk (Ideal.span {j (C'.equation p)}) (j m))) (y : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntiltOfUnits V C' z hFz j hu (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z y) = Ideal.Quotient.mk _ (j y) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntiltOfUnits _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

end

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltNorm_eq_one_of_v_constantCoeff {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O)
    (h : V.v (WittVector.constantCoeff x) = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = 1 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hT, hmul, hadd, -, -, hle, -, -, -, -, hp⟩ := hN ξ hξ
  have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm.sub_teichmuller_constantCoeff_mem_span_p V hN x
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hsub
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x - WittVector.teichmuller p (WittVector.constantCoeff x)) < 1 := by
    rw [← hy, hmul]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) ≤ 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) :=
          mul_le_mul_of_nonneg_right (hle y) zero_le'
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) := one_mul _
      _ < 1 := hp
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p (WittVector.constantCoeff x)) = 1 := by rw [hT, h]
  rw [← h1]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt V hN hξ _ _ (by rw [h1]; exact hlt)

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.TiltEmbedding
