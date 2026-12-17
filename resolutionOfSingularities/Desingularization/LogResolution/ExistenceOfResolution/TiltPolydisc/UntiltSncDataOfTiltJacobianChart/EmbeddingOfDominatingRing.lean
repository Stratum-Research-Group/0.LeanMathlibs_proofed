import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPointOverCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPointsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.PointAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltValuationSubring
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.EmbeddingOfDominatingRing
set_option synthInstance.maxHeartbeats 200000
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_embedding_of_dominates (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    (M : Submonoid ℤ) [IsLocalization M Λ] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hRX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R ⊆ F.X)
    (hπ : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)})
    {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) {R R₀ : Subalgebra Λ K} (hRW : R ∈ W) (hR₀ : R₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R₀) (h1 : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R) :
    ∃ (ξ : WittVector p O) (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (e : K →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ),
      (∀ x ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (e x) ≤ 1) ∧ (∀ x ∈ R, ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (e x) < 1) := by
  obtain ⟨w, hwR, hwc, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsSeminormCentredWithBoundaryNorm_of_valuativeCriterion Λ hVT hP hI K jj F W R hW hRW ⟨R₀, hRX hR₀, hd⟩ h1
  have c₀ : w.IsCentredAt R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hd
  have hDR : D.R ≤ R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀
  have hb₀ : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R₀ := by
    intro h
    apply h1
    rw [hI.pull_self F.var F.idl (hRX hR₀)] at h
    exact Submodule.subset_span ⟨R₀, hRX hR₀, hd, h⟩
  have hπR₀ : ((D.πR : D.R) : K) ∈ R₀ := hDR (D.πR).2
  have hnu : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₀ ((D.πR : D.R) : K) := by
    intro hu
    apply hb₀
    rw [hπ R₀ hR₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.one_mem_spanIn_singleton_iff hπR₀]
    exact hu
  have hlt : w.v ((D.πR : D.R) : K) < 1 := ((c₀.2 _ hπR₀).2).2 hnu
  obtain ⟨-, -, hcz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isDomain_noetherian_charZero_of_localization Λ K M
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_natCast_p_eq_untiltUniformizer_mul D
  have hp0 : ((p : ℕ) : K) ≠ 0 := by
    have : ((p : ℕ) : K) = algebraMap Λ K ((p : ℕ) : Λ) := by simp
    rw [this]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective Λ K)).2
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hπ0 : ((D.πR : D.R) : K) ≠ 0 := by
    intro h0
    apply hp0
    rw [hz, h0, zero_mul]
  have hpos : 0 < w.v ((D.πR : D.R) : K) := by
    have hmem : ((D.πR : D.R) : K) ∈ w.R := by rw [hwR]; exact Algebra.mem_top
    rcases (w.nonneg _).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (w.supp _ hmem).1 h.symm
      apply this
      refine ⟨hmem, hπ0, ?_⟩
      rw [hwR]
      exact Algebra.mem_top
  have hwt : w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hB hV hI hP F D.R _ hRX hπ (D.πR).2 w
      (by rw [hwR]; exact hB.top hCR.2.1) (fun f hf => (c₀.2 f (hDR hf)).1) hpos hlt
  obtain ⟨hwX, hπw, Rc, ⟨hRs, hRb⟩, hc⟩ := hwt
  have hzR : ((z : D.R) : K) ∈ Rc := (hB.spec_iff.1 hRs).2.1 z.2
  have hpR : ((p : ℕ) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π Rc := by
    rw [hπ Rc hRs, hz]
    show _ ∈ ((Submodule.span Rc {((D.πR : D.R) : K)} : Submodule Rc K) : Set K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨_, hzR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  have hFp := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.residueChar_eq_of_natCast_mem_pullback F Rc (hRX hRs) hRb hpR
  have hle : D.R ≤ w.R := by rw [hwR]; exact le_top
  have hwp : w.v ((p : ℕ) : K) < 1 := by
    rw [hz, w.mul _ (hle (D.πR).2) _ (hle z.2)]
    calc w.v _ * w.v _ ≤ w.v _ * 1 := mul_le_mul_of_nonneg_left ((c₀.2 _ (hDR z.2)).1) (w.nonneg _)
      _ = _ := mul_one _
      _ < 1 := hlt
  have hOf : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsUntiltPointOver Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsUntiltPointOver_of_isLocalization_int Λ M (fun _ _ _ _ _ _ V' => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPointOfSeminorm V')
    (fun _ _ _ _ _ _ V' => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V')
  obtain ⟨P, hPw⟩ := hOf K p O V hAC hF1 jj F hFp w ⟨hwX, hπw, Rc, hRX hRs, hc⟩ hwp
  have hPR : ∀ x : K, x ∈ P.R := fun x => by rw [← hPw.1, hwR]; exact Algebra.mem_top
  let ι₀ : K →+* P.R :=
    { toFun := fun x => ⟨x, hPR x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let e : K →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ := (P.η : P.R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ).comp ι₀
  have key : ∀ x, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (e x) : ℝ) = w.v x := by
    intro x
    rw [hPw.2 x]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos (hPR x)]
    rfl
  refine ⟨P.ξ, P.dist, e, fun x hx => ?_, fun x hx hxu => ?_⟩
  · have := (hwc.2 x hx).1
    rw [← key] at this
    exact_mod_cast this
  · have := ((hwc.2 x hx).2).2 hxu
    rw [← key] at this
    exact_mod_cast this

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.EmbeddingOfDominatingRing
