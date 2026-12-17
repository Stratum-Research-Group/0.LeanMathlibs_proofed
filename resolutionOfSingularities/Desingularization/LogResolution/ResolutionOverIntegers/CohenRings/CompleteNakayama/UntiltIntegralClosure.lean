import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal Pointwise
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm (toFun_ne_zero_of_point_eq_top toFun_pow_of_point_eq_top toFun_sum_le_of_point_eq_top)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UntiltIntegralClosureOfNormBound

theorem toFun_le_pow_of_untiltPoint_bound (V : PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] [Field kb] [CharP kb p] [Field Kb] [Algebra kb Kb] {red₀ : Λ →+* kb} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (d : ℕ) (h : K) (hCh : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hRC : IsReductionCompatible V red D) (hT : ∀ f ∈ T, f ∈ D.R)
    (mm : ℕ) (c : T → K) (hc : ((D.πR : K)) ^ mm = ∑ f : T, c f * f) (hcR : ∀ f, c f ∈ D.R) (hh : h ∈ D.R)
    (hP : ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) j, D.IsChartLift V P j → P.seminorm h ≤ untiltMaxNorm P T ^ d)
    (w : LocalSeminorm Λ K) (hw : w.R = ⊤) (h1 : ∀ a ∈ D.R, w.v a ≤ 1) {f₀ : K} (hf₀T : f₀ ∈ T)
    (hf₀ : ∀ f ∈ T, w.v f ≤ w.v f₀) : w.v h ≤ w.v f₀ ^ d := by
  have top : ∀ x : K, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hπ1 : w.v ((D.πR : D.R) : K) ≤ 1 := h1 _ D.πR.2
  have f01 : w.v f₀ ≤ 1 := h1 _ (hT f₀ hf₀T)
  have f0nn : 0 ≤ w.v f₀ := w.nonneg _
  rcases eq_or_lt_of_le hπ1 with e | lt
  · have hs : w.v ((D.πR : K) ^ mm) ≤ w.v f₀ := by
      rw [hc]
      refine toFun_sum_le_of_point_eq_top w hw _ _ f0nn fun f _ => ?_
      rw [w.mul _ (top _) _ (top _)]
      calc w.v (c f) * w.v f ≤ 1 * w.v f₀ :=
            mul_le_mul (h1 _ (hcR f)) (hf₀ f f.2) (w.nonneg _) zero_le_one
        _ = w.v f₀ := one_mul _
    rw [toFun_pow_of_point_eq_top w hw, e, one_pow] at hs
    rw [le_antisymm f01 hs, one_pow]
    exact h1 h hh
  · have hne : w.v ((D.πR : D.R) : K) ≠ 0 := toFun_ne_zero_of_point_eq_top w hw (uniformizer_ne_zero hB D)
    have hpos : 0 < w.v ((D.πR : D.R) : K) := lt_of_le_of_ne (w.nonneg _) (Ne.symm hne)
    have hp : w.v (p : K) < 1 := by
      have := toFun_lt_one_of_not_isUnit D w hw h1 lt (not_isUnit_p hB)
      rwa [map_natCast] at this
    have ht : ∀ i, w.v (algebraMap Λ K (t i)) < 1 := fun i => toFun_lt_one_of_not_isUnit D w hw h1 lt (not_isUnit_param hB i)
    obtain ⟨P, hPR, hPv⟩ := exists_untiltPoint_liesOver_of_le_one V hB hAC hF1 hCh w hw h1 hp ht
    have hsub : ∀ x : D.R, (x : K) ∈ P.R := fun x => by rw [← hPR]; exact top _
    obtain ⟨j, hj⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K kb Kb hB hAC red D P hRC hsub
      (fun x => by rw [← hPv]; exact h1 _ x.2) (by rw [← hPv]; exact hpos) (by rw [← hPv]; exact lt)
    have hu : untiltMaxNorm P T ≤ w.v f₀ := by
      unfold untiltMaxNorm
      exact Real.iSup_le (fun f => Real.iSup_le (fun hf => by rw [← hPv]; exact hf₀ f hf) f0nn) f0nn
    have := hP P j hj
    rw [← hPv] at this
    exact this.trans (pow_le_pow_left₀ (Real.iSup_nonneg fun f => Real.iSup_nonneg fun _ => by
      rw [← hPv]; exact w.nonneg f) hu d)

end UntiltIntegralClosureOfNormBound

theorem untiltIntegralClosureOfNormBound_of_frobeniusLiftBase (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : UntiltIntegralClosureOfNormBound V Λ kb hB := by
  haveI := hB.noeth
  have hBa : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hI : IntegralClosureProperties Λ := integralClosureProperties_of_chartAxioms Λ hBa
  have hV : ValuativeCriterion Λ := valuativeCriterion_of_integralClosureProperties Λ hBa hI
  intro hAC hF1 K Kb _ _ _ _ _ _ red D T d h hCh _hred hRC hT ⟨mm, c, hc, hcR⟩ hh hP
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hc ▸ pow_ne_zero mm (UntiltIntegralClosureOfNormBound.uniformizer_ne_zero hB D))
  have hf0 : (f : K) ≠ 0 := right_ne_zero_of_mul hf
  have hfin : ((T : Set K) ^ d).Finite := by
    classical
    rw [← Finset.coe_pow]
    exact Finset.finite_toSet _
  have hne : ∃ g ∈ (T : Set K) ^ d, g ≠ 0 := ⟨(f : K) ^ d, Set.pow_mem_pow f.2, pow_ne_zero _ hf0⟩
  rw [Submodule.span_pow]
  show h ∈ idealIntegralClosure D.R (spanIn D.R ((T : Set K) ^ d))
  rw [hI.span.2.1, hI.val]
  intro Ov hOv hROv
  obtain ⟨R', ⟨hR'spec, hdom⟩, -⟩ := hBa.centre (hBa.val hOv).1 hROv
  have hPt : IsChartPoint R' := ⟨D.R, hCh, hR'spec⟩
  have hR'le : D.R ≤ R' := (hBa.spec_iff.1 hR'spec).2.1
  have hloc : h ∈ idealIntegralClosure R' ((T : Set K) ^ d) := by
    refine (hV.test hPt hfin hne).2 fun w hw hcw => ?_
    have h1 : ∀ a ∈ D.R, w.v a ≤ 1 := fun a ha => (hcw.2 a (hR'le ha)).1
    obtain ⟨f₀, hf₀T, hf₀⟩ := T.exists_max_image w.v ⟨f, f.2⟩
    refine ⟨f₀ ^ d, Set.pow_mem_pow hf₀T, ?_⟩
    rw [toFun_pow_of_point_eq_top w hw]
    exact UntiltIntegralClosureOfNormBound.toFun_le_pow_of_untiltPoint_bound V hB hAC hF1 red D T d h hCh hRC hT mm c hc hcR hh hP w hw h1 hf₀T hf₀
  exact hI.val.1 hloc Ov hOv hdom.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
