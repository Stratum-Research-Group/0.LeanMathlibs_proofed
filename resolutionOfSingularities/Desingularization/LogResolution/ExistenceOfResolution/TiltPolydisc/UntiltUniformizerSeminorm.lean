import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound.UntiltPointOver
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPointSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm
section
open NNReal Pointwise
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound.value_le_pow_of_untilt_bound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K)
    (d : ℕ) (h : K) (hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D) (hT : ∀ f ∈ T, f ∈ D.R) (m : ℕ)
    (c : T → K) (hc : ((D.πR : K)) ^ m = ∑ f : T, c f * f) (hcR : ∀ f, c f ∈ D.R) (hh : h ∈ D.R)
    (hP : ∀ P j, D.IsChartLiftOf V P j → P.seminorm h ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d)
    (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K) (hw : w.R = ⊤) (h1 : ∀ a ∈ D.R, w.v a ≤ 1) {f₀ : K} (hf₀T : f₀ ∈ T)
    (hf₀ : ∀ f ∈ T, w.v f ≤ w.v f₀) : w.v h ≤ w.v f₀ ^ d := by
  have top : ∀ x : K, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hπ1 : w.v ((D.πR : D.R) : K) ≤ 1 := h1 _ D.πR.2
  have f01 : w.v f₀ ≤ 1 := h1 _ (hT f₀ hf₀T)
  have f0nn : 0 ≤ w.v f₀ := w.nonneg _
  rcases eq_or_lt_of_le hπ1 with e | lt
  · have hs : w.v ((D.πR : K) ^ m) ≤ w.v f₀ := by
      rw [hc]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_sum_le_of_point_eq_top w hw _ _ f0nn fun f _ => ?_
      rw [w.mul _ (top _) _ (top _)]
      calc w.v (c f) * w.v f ≤ 1 * w.v f₀ :=
            mul_le_mul (h1 _ (hcR f)) (hf₀ f f.2) (w.nonneg _) zero_le_one
        _ = w.v f₀ := one_mul _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_pow_of_point_eq_top w hw, e, one_pow] at hs
    rw [le_antisymm f01 hs, one_pow]
    exact h1 h hh
  · have hne : w.v ((D.πR : D.R) : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_ne_zero_of_point_eq_top w hw (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.untiltUniformizer_ne_zero (O := O) D)
    have hpos : 0 < w.v ((D.πR : D.R) : K) := lt_of_le_of_ne (w.nonneg _) (Ne.symm hne)
    have hp : w.v (p : K) < 1 := by
      obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.untiltUniformizer_dvd_p D
      have : (p : K) = ((D.πR : D.R) : K) * (z : K) := by
        have := congrArg (fun x : D.R => (x : K)) hz; simpa using this
      rw [this, w.mul _ (top _) _ (top _)]
      calc w.v ((D.πR : D.R) : K) * w.v (z : K) ≤ w.v ((D.πR : D.R) : K) * 1 :=
            mul_le_mul_of_nonneg_left (h1 _ z.2) (w.nonneg _)
        _ < 1 := by rw [mul_one]; exact lt
    obtain ⟨P, hPR, hPv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound.exists_untilt_point_over V M hAC hF1 hCh w hw h1 hp
    have hsub : ∀ x : D.R, (x : K) ∈ P.R := fun x => by rw [← hPR]; exact top _
    obtain ⟨j, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsChartLiftOfUntiltPoint_of_liftsModDistinguishedUnique V Λ K kb Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.liftsModDistinguishedUnique_of_isLocalization V Λ M) hAC red D P hRC hsub
      (fun x => by rw [← hPv]; exact h1 _ x.2) (by rw [← hPv]; exact hpos) (by rw [← hPv]; exact lt)
      (fun a => by
        have e1 : (⟨((algebraMap Λ D.R a : D.R) : K), hsub _⟩ : P.R) = algebraMap Λ P.R a := Subtype.ext rfl
        rw [e1, P.η.commutes]
        rfl)
    have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ≤ w.v f₀ := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm
      exact Real.iSup_le (fun f => Real.iSup_le (fun hf => by rw [← hPv]; exact hf₀ f hf) f0nn) f0nn
    have := hP P j hj
    rw [← hPv] at this
    exact this.trans (pow_le_pow_left₀ (Real.iSup_nonneg fun f => Real.iSup_nonneg fun _ => by rw [← hPv]; exact w.nonneg f) hu d)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_uniformizer_seminorm_of_localization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ red D T d h hCh _hred hRC hT ⟨m, c, hc, hcR⟩ hh hP
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hc ▸ pow_ne_zero m (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.untiltUniformizer_ne_zero (O := O) D))
  have hf0 : (f : K) ≠ 0 := right_ne_zero_of_mul hf
  have hfin : ((T : Set K) ^ d).Finite := by
    classical
    rw [← Finset.coe_pow]
    exact Finset.finite_toSet _
  have hne : ∃ g ∈ (T : Set K) ^ d, g ≠ 0 := ⟨(f : K) ^ d, Set.pow_mem_pow f.2, pow_ne_zero _ hf0⟩
  rw [Submodule.span_pow]
  show h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn D.R ((T : Set K) ^ d))
  rw [hI.span.2.1, hI.val]
  intro Ov hOv hROv
  obtain ⟨R', ⟨hR'spec, hdom⟩, -⟩ := hB.centre (hB.val hOv).1 hROv
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R' := ⟨D.R, hCh, hR'spec⟩
  have hR'le : D.R ≤ R' := (hB.spec_iff.1 hR'spec).2.1
  have hloc : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R' ((T : Set K) ^ d) := by
    refine (hV.test hPt hfin hne).2 fun w hw hcw => ?_
    have h1 : ∀ a ∈ D.R, w.v a ≤ 1 := fun a ha => (hcw.2 a (hR'le ha)).1
    obtain ⟨f₀, hf₀T, hf₀⟩ := T.exists_max_image w.v ⟨f, f.2⟩
    refine ⟨f₀ ^ d, Set.pow_mem_pow hf₀T, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_pow_of_point_eq_top w hw]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound.value_le_pow_of_untilt_bound V M hAC hF1 red D T d h hCh hRC hT m c hc hcR hh hP w hw h1 hf₀T hf₀
  exact hI.val.1 hloc Ov hOv hdom.1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm
