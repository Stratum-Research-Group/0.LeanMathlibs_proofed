import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.NonZeroDivisorsModCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOverBaseSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointsOverBase
section
open NNReal Pointwise
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.value_le_pow_of_tilt_bound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    [CharP kb p]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset Kb) (d : ℕ) (h : Kb) (hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D)
    (hT : ∀ f ∈ T, f ∈ D.Rb) (m : ℕ) (c : T → Kb) (hc : ((D.πRb : Kb)) ^ m = ∑ f : T, c f * f)
    (hcR : ∀ f, c f ∈ D.Rb) (hh : h ∈ D.Rb) (hP : ∀ τP τ, D.IsChartTiltOf V τP τ → τP.seminorm h ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP T ^ d)
    (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) (hw : w.R = ⊤) (h1 : ∀ a ∈ D.Rb, w.v a ≤ 1) {f₀ : Kb} (hf₀T : f₀ ∈ T)
    (hf₀ : ∀ f ∈ T, w.v f ≤ w.v f₀) : w.v h ≤ w.v f₀ ^ d := by
  have top : ∀ x : Kb, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hπ1 : w.v ((D.πRb : D.Rb) : Kb) ≤ 1 := h1 _ D.πRb.2
  have f01 : w.v f₀ ≤ 1 := h1 _ (hT f₀ hf₀T)
  have f0nn : 0 ≤ w.v f₀ := w.nonneg _
  rcases eq_or_lt_of_le hπ1 with e | lt
  · have hs : w.v ((D.πRb : Kb) ^ m) ≤ w.v f₀ := by
      rw [hc]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_sum_le_of_point_eq_top w hw _ _ f0nn fun f _ => ?_
      rw [w.mul _ (top _) _ (top _)]
      calc w.v (c f) * w.v f ≤ 1 * w.v f₀ :=
            mul_le_mul (h1 _ (hcR f)) (hf₀ f f.2) (w.nonneg _) zero_le_one
        _ = w.v f₀ := one_mul _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_pow_of_point_eq_top w hw, e, one_pow] at hs
    rw [le_antisymm f01 hs, one_pow]
    exact h1 h hh
  · have hne : w.v ((D.πRb : D.Rb) : Kb) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_ne_zero_of_point_eq_top w hw (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.tilt_boundary_ne_zero D)
    have hpos : 0 < w.v ((D.πRb : D.Rb) : Kb) := lt_of_le_of_ne (w.nonneg _) (Ne.symm hne)
    obtain ⟨τP, hlin, hτR, hτv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointsOverBase.exists_tiltPoint_isLinearOverBase_liesOver V hkb hF1 w D.Rb hCh.1 ⊥ (by rw [hw]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointsOverBase.top_eq_localizationAt_bot D.Rb hCh.2.1)
    have hsub : ∀ x : D.Rb, (x : Kb) ∈ τP.R := fun x => by rw [← hτR]; exact top _
    obtain ⟨τ, hτ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltPoint_lifts V Λ K kb Kb red D τP hRC hsub
      (fun x => by rw [← hτv]; exact h1 _ x.2) (by rw [← hτv]; exact hpos) (by rw [← hτv]; exact lt)
      (fun a => hlin a _)
    have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP T ≤ w.v f₀ := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm
      exact Real.iSup_le (fun f => Real.iSup_le (fun hf => by rw [← hτv]; exact hf₀ f hf) f0nn) f0nn
    have := hP τP τ hτ
    rw [← hτv] at this
    exact this.trans (pow_le_pow_left₀ (Real.iSup_nonneg fun f => Real.iSup_nonneg fun _ => by
      rw [← hτv]; exact w.nonneg f) hu d)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_points_over_base_of_prime_field (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] [CharP kb p] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties kb)
    (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound V Λ kb := by
  intro _hAC hF1 K Kb _ _ _ _ _ _ red D T d h hCh _hred hRC hT ⟨m, c, hc, hcR⟩ hh hP
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hc ▸ pow_ne_zero m (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.tilt_boundary_ne_zero D))
  have hf0 : (f : Kb) ≠ 0 := right_ne_zero_of_mul hf
  have hfin : ((T : Set Kb) ^ d).Finite := by
    classical
    rw [← Finset.coe_pow]
    exact Finset.finite_toSet _
  have hne : ∃ g ∈ (T : Set Kb) ^ d, g ≠ 0 := ⟨(f : Kb) ^ d, Set.pow_mem_pow f.2, pow_ne_zero _ hf0⟩
  rw [Submodule.span_pow]
  show h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn D.Rb ((T : Set Kb) ^ d))
  rw [hI.span.2.1, hI.val]
  intro Ov hOv hROv
  obtain ⟨R', ⟨hR'spec, hdom⟩, -⟩ := hB.centre (hB.val hOv).1 hROv
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R' := ⟨D.Rb, hCh, hR'spec⟩
  have hR'le : D.Rb ≤ R' := (hB.spec_iff.1 hR'spec).2.1
  have hloc : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R' ((T : Set Kb) ^ d) := by
    refine (hV.test hPt hfin hne).2 fun w hw hcw => ?_
    have h1 : ∀ a ∈ D.Rb, w.v a ≤ 1 := fun a ha => (hcw.2 a (hR'le ha)).1
    obtain ⟨f₀, hf₀T, hf₀⟩ := T.exists_max_image w.v ⟨f, f.2⟩
    refine ⟨f₀ ^ d, Set.pow_mem_pow hf₀T, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_pow_of_point_eq_top w hw]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.value_le_pow_of_tilt_bound V hkb hF1 red D T d h hCh hRC hT m c hc hcR hh hP w hw h1 hf₀T hf₀
  exact hI.val.1 hloc Ov hOv hdom.1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointsOverBase
