import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal Pointwise
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm (toFun_ne_zero_of_point_eq_top toFun_pow_of_point_eq_top toFun_sum_le_of_point_eq_top)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace TiltIntegralClosureOfNormBound

theorem toFun_le_pow_of_tiltPoint_bound (V : PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field kb] [CharP kb p]
    [Field Kb] [Algebra kb Kb] (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset Kb) (d : ℕ) (h : Kb) (hCh : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hRC : IsReductionCompatible V red D)
    (hT : ∀ f ∈ T, f ∈ D.Rb) (mm : ℕ) (c : T → Kb) (hc : ((D.πRb : Kb)) ^ mm = ∑ f : T, c f * f)
    (hcR : ∀ f, c f ∈ D.Rb) (hh : h ∈ D.Rb) (hP : ∀ τP τ, D.IsChartForm V τP τ → τP.seminorm h ≤ tiltMaxNorm τP T ^ d)
    (w : LocalSeminorm kb Kb) (hw : w.R = ⊤) (h1 : ∀ a ∈ D.Rb, w.v a ≤ 1) {f₀ : Kb} (hf₀T : f₀ ∈ T)
    (hf₀ : ∀ f ∈ T, w.v f ≤ w.v f₀) : w.v h ≤ w.v f₀ ^ d := by
  have top : ∀ x : Kb, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hπ1 : w.v ((D.πRb : D.Rb) : Kb) ≤ 1 := h1 _ D.πRb.2
  have f01 : w.v f₀ ≤ 1 := h1 _ (hT f₀ hf₀T)
  have f0nn : 0 ≤ w.v f₀ := w.nonneg _
  rcases eq_or_lt_of_le hπ1 with e | lt
  · have hs : w.v ((D.πRb : Kb) ^ mm) ≤ w.v f₀ := by
      rw [hc]
      refine toFun_sum_le_of_point_eq_top w hw _ _ f0nn fun f _ => ?_
      rw [w.mul _ (top _) _ (top _)]
      calc w.v (c f) * w.v f ≤ 1 * w.v f₀ :=
            mul_le_mul (h1 _ (hcR f)) (hf₀ f f.2) (w.nonneg _) zero_le_one
        _ = w.v f₀ := one_mul _
    rw [toFun_pow_of_point_eq_top w hw, e, one_pow] at hs
    rw [le_antisymm f01 hs, one_pow]
    exact h1 h hh
  · have hne : w.v ((D.πRb : D.Rb) : Kb) ≠ 0 := toFun_ne_zero_of_point_eq_top w hw (tiltUniformizer_ne_zero D)
    have hpos : 0 < w.v ((D.πRb : D.Rb) : Kb) := lt_of_le_of_ne (w.nonneg _) (Ne.symm hne)
    obtain ⟨τP, hτR, hτv⟩ := exists_tiltPoint_liesOver_of_localizationAt V hF1 w D.Rb hCh.1 ⊥
      (by rw [hw]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointsOverBase.top_eq_localizationAt_bot D.Rb hCh.2.1)
    have hsub : ∀ x : D.Rb, (x : Kb) ∈ τP.R := fun x => by rw [← hτR]; exact top _
    obtain ⟨τ, hτ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint V Λ K kb Kb red D τP hRC hsub
      (fun x => by rw [← hτv]; exact h1 _ x.2) (by rw [← hτv]; exact hpos) (by rw [← hτv]; exact lt)
    have hu : tiltMaxNorm τP T ≤ w.v f₀ := by
      unfold tiltMaxNorm
      exact Real.iSup_le (fun f => Real.iSup_le (fun hf => by rw [← hτv]; exact hf₀ f hf) f0nn) f0nn
    have := hP τP τ hτ
    rw [← hτv] at this
    exact this.trans (pow_le_pow_left₀ (Real.iSup_nonneg fun f => Real.iSup_nonneg fun _ => by
      rw [← hτv]; exact w.nonneg f) hu d)

end TiltIntegralClosureOfNormBound

theorem tiltIntegralClosureOfNormBound_of_frobeniusLiftBase (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : TiltIntegralClosureOfNormBound V Λ kb hB := by
  have hBa : ChartAxioms kb := chartAxioms_of_isNoetherianRing kb
  have hI : IntegralClosureProperties kb := integralClosureProperties_of_chartAxioms kb hBa
  have hV : ValuativeCriterion kb := valuativeCriterion_of_integralClosureProperties kb hBa hI
  intro _hAC hF1 K Kb _ _ _ _ _ _ red D T d h hCh _hred hRC hT ⟨mm, c, hc, hcR⟩ hh hP
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hc ▸ pow_ne_zero mm (TiltIntegralClosureOfNormBound.tiltUniformizer_ne_zero D))
  have hf0 : (f : Kb) ≠ 0 := right_ne_zero_of_mul hf
  have hfin : ((T : Set Kb) ^ d).Finite := by
    classical
    rw [← Finset.coe_pow]
    exact Finset.finite_toSet _
  have hne : ∃ g ∈ (T : Set Kb) ^ d, g ≠ 0 := ⟨(f : Kb) ^ d, Set.pow_mem_pow f.2, pow_ne_zero _ hf0⟩
  rw [Submodule.span_pow]
  show h ∈ idealIntegralClosure D.Rb (spanIn D.Rb ((T : Set Kb) ^ d))
  rw [hI.span.2.1, hI.val]
  intro Ov hOv hROv
  obtain ⟨R', ⟨hR'spec, hdom⟩, -⟩ := hBa.centre (hBa.val hOv).1 hROv
  have hPt : IsChartPoint R' := ⟨D.Rb, hCh, hR'spec⟩
  have hR'le : D.Rb ≤ R' := (hBa.spec_iff.1 hR'spec).2.1
  have hloc : h ∈ idealIntegralClosure R' ((T : Set Kb) ^ d) := by
    refine (hV.test hPt hfin hne).2 fun w hw hcw => ?_
    have h1 : ∀ a ∈ D.Rb, w.v a ≤ 1 := fun a ha => (hcw.2 a (hR'le ha)).1
    obtain ⟨f₀, hf₀T, hf₀⟩ := T.exists_max_image w.v ⟨f, f.2⟩
    refine ⟨f₀ ^ d, Set.pow_mem_pow hf₀T, ?_⟩
    rw [toFun_pow_of_point_eq_top w hw]
    exact TiltIntegralClosureOfNormBound.toFun_le_pow_of_tiltPoint_bound V hF1 red D T d h hCh hRC hT mm c hc hcR hh hP w hw h1 hf₀T hf₀
  exact hI.val.1 hloc Ov hOv hdom.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
