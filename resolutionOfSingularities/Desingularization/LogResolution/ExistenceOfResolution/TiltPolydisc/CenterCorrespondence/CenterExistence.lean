import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.CenterExistence
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.pow_mem_spanIn_of_eq_sum {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R₀ : Subalgebra k K} (hle : A ≤ R₀)
    {T : Finset K} {g : K} {m : ℕ} {c : T → K} (he : g ^ m = ∑ f : T, c f * f) (hc : ∀ f, c f ∈ A) :
    g ^ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R₀ (T : Set K) := by
  show _ ∈ ((Submodule.span R₀ (T : Set K) : Submodule R₀ K) : Set K)
  rw [SetLike.mem_coe, he]
  refine Submodule.sum_mem _ fun f _ => ?_
  have : c f * (f : K) = (⟨c f, hle (hc f)⟩ : R₀) • (f : K) := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span f.2)

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_untiltCenter (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hNC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizedBlowupValuativeCriterion Λ)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (Tb : Finset Kb) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R)
    (hMP : D.IsMatchedWithPolyCondition V T Tb) {Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K} {j : D.S →+* WittVector p O} (hj : D.IsChartLiftOf V Q j) :
    ∃ R', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) Q R' := by
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder Λ K p O V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) Q
  obtain ⟨hjR, -⟩ := id hj
  have hsub : D.R ≤ w.R := fun x hx => by rw [hw.1]; exact hjR ⟨x, hx⟩
  obtain ⟨R₀, hR₀, c₀⟩ := hP.cen_ex hsub (fun f hf => by
    rw [hw.2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_le V D Q j hj ⟨f, hf⟩)
  have hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) := hV.spec_var hch
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.span_is_ideal_sheaf hB hMP.1 hMP.2.2.1
  obtain ⟨m, c, he, hc⟩ := hMP.2.2.2.2.1
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.pow_mem_spanIn_of_eq_sum (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀) he hc
  have hpi := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_uniformizer V D Q j hj
  have hv : 0 < w.v (((D.πR : D.R) : K) ^ m) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_pow_of_mem w (hsub (D.πR).2) m, hw.2, hpi.1]; exact pow_pos hpi.2.1 m
  have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.idealNorm_pos_of_mem hP hI hW ⟨subset_rfl, fun R hR => ⟨D.R, hch, hR, subset_rfl⟩⟩ hJ hR₀ c₀ hmem hv
  obtain ⟨R', hR', hc'⟩ := hNC K (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) _ w hW hJ ⟨R₀, hR₀, c₀⟩ hpos
  exact ⟨R', hR', w, hw, hc'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_tiltCenter (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hNC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizedBlowupValuativeCriterion kb)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (Tb : Finset Kb) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb)
    (hMP : D.IsMatchedWithPolyCondition V T Tb) {τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb} {τ : D.S →+* O} (hτ : D.IsChartTiltOf V τQ τ) :
    ∃ Rb', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (Tb : Set Kb))) τQ Rb' := by
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_liesOver_of_isLinearOverBase V τQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.isLinearOverBase_of_isChartTiltOf V D τQ τ hτ)
  obtain ⟨hR, -, htp, -⟩ := id hτ
  have hsub : D.Rb ≤ w.R := fun x hx => by rw [hw.1]; exact hR ⟨x, hx⟩
  obtain ⟨R₀, hR₀, c₀⟩ := hP.cen_ex hsub (fun f hf => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
    rw [hw.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τQ τ hτ ⟨f, hf⟩ s hs]; exact_mod_cast V.le_one _)
  have hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) := hV.spec_var hch
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.span_is_ideal_sheaf hB hMP.2.1 hMP.2.2.2.1
  obtain ⟨m, c, he, hc⟩ := hMP.2.2.2.2.2.1
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.pow_mem_spanIn_of_eq_sum (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀) he hc
  have hv : 0 < w.v (((D.πRb : D.Rb) : Kb) ^ m) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_pow_of_mem w (hsub (D.πRb).2) m, hw.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_tiltUniformizer_eq_v_tiltUniformizer V D τQ τ hτ]
    exact pow_pos (by exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))) m
  have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.idealNorm_pos_of_mem hP hI hW ⟨subset_rfl, fun R hR => ⟨D.Rb, hch, hR, subset_rfl⟩⟩ hJ hR₀ c₀ hmem hv
  obtain ⟨R', hR', hc'⟩ := hNC Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) _ w hW hJ ⟨R₀, hR₀, c₀⟩ hpos
  exact ⟨R', hR', w, hw, hc'⟩

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.CenterExistence
