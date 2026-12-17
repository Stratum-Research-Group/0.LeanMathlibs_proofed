import Foliation.Curves.GlobalStep.ModelIdealBasics
import Foliation.Compat.Patching.MonomialBlowupStep

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Submodule GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : GradedVarietyWithBoundary k K j}

theorem nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) {J : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.space J) : IsNormalVariety (normalizedBlowup F.space J) ∧ F.grading.IsCoveredByInvariantCharts (normalizedBlowup F.space J) ∧ IsProperBirational (normalizedBlowup F.space J) F.space ∧
      F.IsAdmissibleIdeal (normalizedBlowup F.space J) (pullback F.space F.π) ∧ F.tube (normalizedBlowup F.space J) = F.tube F.space ∧
      ∀ R, (R ∈ normalizedBlowup F.space J ∧ (1 : K) ∈ pullback F.space F.π R) ↔ (R ∈ F.space ∧ (1 : K) ∈ F.π R) := by
  obtain ⟨v1, v2, -, v4, v5⟩ := hN2.nblVariety0 K j F F.space J F.isVariety F.grading_isCoveredByInvariantCharts hJ.1 hJ.2.1
  have md := (hN.var F.isVariety hJ.1).2.1
  have pq := hI.pull_idl (W := F.space) (W' := normalizedBlowup F.space J) (J := F.π) F.isVariety (isOpenIn_self_of_isVariety' v1) md.1 F.isCoherentIdeal_boundaryIdeal
  refine ⟨v1, v2, md, ⟨pq.1, pq.2.2 F.grading F.grading_isCoveredByInvariantCharts v2 F.πinv, isCosupportedIn_self_of_isOpenIn (isOpenIn_self_of_isVariety' v1) pq.1⟩, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨h1, h2, R, hR, c⟩
      obtain ⟨R0, h0, d⟩ := md.1 R hR
      exact ⟨h1, h2, R0, h0, hasCenter_of_dominates c d⟩
    · rintro ⟨h1, h2, R, hR, c⟩
      obtain ⟨R', ⟨a, b⟩, -⟩ := v5 w ⟨R, hR, c⟩ ⟨w.R, h1, rfl, isAdmissibleIdeal_one_mem_of_one_mem_frameIdeal hJ h1 h2⟩
      exact ⟨h1, h2, R', a, b⟩
  · intro R; constructor
    · rintro ⟨hR, h1⟩
      obtain ⟨R0, h0, d⟩ := md.1 R hR
      have hl := isLocalSubalgebra_of_mem_isVariety hB v1 hR
      rw [hI.pull_at (J := F.π) F.isVariety h0 hl d] at h1
      have o : (1 : K) ∈ F.π R0 := by
        by_contra hn
        have s : F.π R0 ⊆ nonUnits R := fun f hf => d.2 ⟨isCoherentIdeal_subset_of_isOpenIn (isOpenIn_self_of_isVariety' F.isVariety) F.isCoherentIdeal_boundaryIdeal h0 hf,
          fun u => hn (one_mem_of_isUnitIn_mem (isCoherentIdeal_spanIn_eq_of_isOpenIn (isOpenIn_self_of_isVariety' F.isVariety) F.isCoherentIdeal_boundaryIdeal h0) hf u)⟩
        have h3 : (1 : K) ∈ nonUnits R := by rw [← hB.nonU_add hl]; exact span_mono s h1
        exact h3.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
      have e : R = R0 := hV.dom_eq v1 hR (v4 R0 h0 (isAdmissibleIdeal_one_mem_of_one_mem_frameIdeal hJ h0 o)) hl (dominates_refl R) d
      rw [e]; exact ⟨h0, o⟩
    · rintro ⟨hR, h1⟩
      exact ⟨v4 R hR (isAdmissibleIdeal_one_mem_of_one_mem_frameIdeal hJ hR h1), one_mem_pull_of_one_mem hR h1⟩

theorem isAdmissibleIdeal_isCosupportedIn_frameIdeal (hI : CoherentIdealProperties k) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.space J) : IsCosupportedIn F.space J F.π := fun R hR => by
  have := hJ.2.2 R hR; rwa [hI.pull_self F.isVariety F.isCoherentIdeal_boundaryIdeal hR] at this

theorem isModel_self_and_isAdmissibleIdeal_frameIdeal (hI : CoherentIdealProperties k) (hN2 : NormalizedBlowupHypotheses k) (F : GradedVarietyWithBoundary k K j) : F.IsModel F.space ∧ F.IsAdmissibleIdeal F.space F.π :=
  ⟨isModelSelf_of_nblVariety0 hN2.nblVariety0 K j F, F.isCoherentIdeal_boundaryIdeal, F.πinv, fun R hR => by
    rw [hI.pull_self F.isVariety F.isCoherentIdeal_boundaryIdeal hR]; exact isCosupportedIn_self_of_isOpenIn (isOpenIn_self_of_isVariety' F.isVariety) F.isCoherentIdeal_boundaryIdeal R hR⟩

theorem existsUnique_centre_of_isModel (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k)
    {W : Model k K} {w : SeminormPoint k K} (hW : F.IsModel W) (hw : w ∈ F.tube F.space) : ∃! R, R ∈ W ∧ w.HasCenter R := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨v1, -, -, -, te, -⟩ := nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ
  rw [← te] at hw
  obtain ⟨-, -, R, hR, c⟩ := hw
  exact ⟨R, ⟨hR, c⟩, fun R' ⟨h', c'⟩ => hPt.cen_uniq v1 h' hR c' c⟩

theorem v_pos_of_ring_eq_top {w : SeminormPoint k K} (wt : w.R = ⊤) {f : K} (f0 : f ≠ 0) : 0 < w.v f := by
  have hm : f ∈ w.R := by rw [wt]; exact Algebra.mem_top
  have : w.v f ≠ 0 := fun h => ((w.supp f hm).1 h) ⟨hm, f0, by rw [wt]; exact Algebra.mem_top⟩
  exact lt_of_le_of_ne (w.nonneg f) (Ne.symm this)

theorem exists_tube_point_centred_of_isModel (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k)
    (hVT : ValuativeCriterion k) {W : Model k K} {R} (hW : F.IsModel W) (hR : R ∈ W) :
    (∃ w ∈ F.tube F.space, w.R = ⊤ ∧ w.HasCenter R) ∧ ((1 : K) ∉ pullback F.space F.π R → ∃ w ∈ F.normalizedTubePoints, w.R = ⊤ ∧ w.HasCenter R) := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨v1, -, md, -⟩ := nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ
  obtain ⟨w, wt, c⟩ := hVT.ex (isPoint_of_mem_isVariety v1 hR)
  obtain ⟨R0, h0, d⟩ := md.1 R hR
  have c0 := hasCenter_of_dominates c d
  have top1 : (1 : K) ∈ F.π w.R := by rw [wt]; exact one_mem_isCoherentIdeal_top hV F.isVariety F.isCoherentIdeal_boundaryIdeal
  have tX : w ∈ F.tube F.space := ⟨by rw [wt]; exact hV.top F.isVariety, top1, R0, h0, c0⟩
  refine ⟨⟨w, tX, wt, c⟩, fun hn => ?_⟩
  obtain ⟨T, tf, tsub, ⟨f, hfT, f0⟩, e⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn (isOpenIn_self_of_isVariety' F.isVariety) F.isCoherentIdeal_boundaryIdeal h0
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hPt.norm (J := F.π) F.isVariety h0 c0 tf ⟨f, hfT⟩ tsub e
  have pos : 0 < idealNorm F.space F.π w :=
    lt_of_lt_of_le (v_pos_of_ring_eq_top wt f0) (hle f (by rw [e]; exact subset_span hfT))
  have lt1 : idealNorm F.space F.π w < 1 := by
    rw [hg]
    have gπ : g ∈ F.π R0 := by rw [e]; exact subset_span hgT
    refine (c0.2 g (tsub hgT)).2.2 fun u => hn ?_
    exact subset_span ⟨R0, h0, d, one_mem_of_isUnitIn_mem (isCoherentIdeal_spanIn_eq_of_isOpenIn (isOpenIn_self_of_isVariety' F.isVariety) F.isCoherentIdeal_boundaryIdeal h0) gπ u⟩
  have ln := Real.log_neg pos lt1
  obtain ⟨w', ⟨pw1, -⟩, pc, pn⟩ := hPt.pow w (-1 / Real.log (idealNorm F.space F.π w)) (div_pos_of_neg_of_neg (by norm_num) ln)
  have pn' := pn F.space F.π F.isVariety F.isCoherentIdeal_boundaryIdeal
  rw [Real.rpow_def_of_pos pos, mul_div_assoc', mul_neg_one, neg_div, div_self ln.ne] at pn'
  refine ⟨w', ⟨⟨by convert hV.top F.isVariety using 1; exact pw1.trans wt, by convert top1 using 2, R0, h0, (pc R0).2 c0⟩, pn'⟩,
    pw1.trans wt, (pc R).2 c⟩

end Foliation.Curves.GlobalStep
