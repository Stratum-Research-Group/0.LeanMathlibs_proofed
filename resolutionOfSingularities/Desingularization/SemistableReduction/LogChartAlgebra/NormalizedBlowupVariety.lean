import Desingularization.SemistableReduction.LogChartAlgebra.ClosedUnitBall
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_normalizedBlowup_hasCenter_of_one_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (hP : SeminormPointProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (w : Desingularization.LogRegularModels.SeminormPoint k K) {R0 : Subalgebra k K} (hR0 : R0 ∈ W)
    (hc : w.HasCenter R0) (hwR : w.R ∈ W) (h1 : (1 : K) ∈ J w.R) : ∃ R', R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J ∧ w.HasCenter R' := by
  obtain ⟨A, hA, hR0A, hAW⟩ := hV.pt hW hR0
  obtain ⟨S, hSf, hSA, ⟨f, hfS, -⟩, hJS⟩ := hJ A hA hAW
  have hAR0 : A ≤ R0 := le_of_mem_spec hB hR0A
  have hAw : A ≤ w.R := hAR0.trans hc.1
  have hAball : A ≤ closedUnitBall w := fun x hx => ⟨hAw hx, (hc.2 x (hAR0 hx)).1⟩
  have hwA : w.R ∈ Desingularization.LogRegularModels.spec A := hV.chart_mem hW hAW hwR hAw
  rw [hJS w.R hwA] at h1
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image S w.v hSf ⟨f, hfS⟩
  have hsR : s ∈ w.R := hAw (hSA hs)
  have hpos : 0 < w.v s := by
    by_contra hle
    have hz : ∀ t ∈ S, t ∈ Desingularization.LogRegularModels.nonUnits w.R := fun t ht =>
      ⟨hAw (hSA ht), (w.supp t (hAw (hSA ht))).1
        (le_antisymm ((hmax t ht).trans (not_lt.1 hle)) (w.nonneg t))⟩
    have hL := hP.loc w
    have h1' : (1 : K) ∈ Desingularization.LogRegularModels.nonUnits w.R := by
      rw [← hB.nonU_add hL]
      exact span_mono hz h1
    exact one_not_mem_nonUnits h1'
  have hsU : Desingularization.LogRegularModels.IsUnitIn w.R s := by
    by_contra hu
    exact hpos.ne' ((w.supp s hsR).2 hu)
  have s0 : s ≠ 0 := hsU.2.1
  have hn : IsNormal w.R := isNormal_of_mem_variety hB hV hW hwR
  have hle := normalizedBlowupChart_le_closedUnitBall hB w hn hAball hSA hmax hsU hpos
  obtain ⟨R', hR'B, hcR'⟩ := hP.cen_ex (A := normalizedBlowupChart A S s) (hle.trans (closedUnitBall_le w)) fun x hx => (hle hx).2
  exact ⟨R', ((hN.charts hW hAW ⟨hSA, hJS⟩).2 ⟨s, hs, s0, hR'B⟩).1, hcR'⟩

theorem normalizedBlowupIsVariety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hP : SeminormPointProperties k) : NormalizedBlowupIsVariety k := by
  intro K _ _ j F W J hW hG hJ hGJ
  have vN := hN.var hW hJ
  refine ⟨vN.1, vN.2.2.2 F.G hG hGJ, vN.2.2.1, fun R hR h1 => ?_, fun w hc hw => ?_⟩
  · rw [hN.of_princ hW hJ hR]
    have hat := hI.at_pt (isOpenIn_self hV hW) hJ hR
    refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
    · rw [spanIn_singleton_one]
      exact hat.1
    · rw [← hat.2.1]
      exact fun x hx => span_mono (Set.singleton_subset_iff.2 h1) hx
  · obtain ⟨R0, hR0, hcR0⟩ := hc
    obtain ⟨R1, hR1, e, h1⟩ := hw
    subst e
    obtain ⟨R', hR', hc'⟩ := exists_mem_normalizedBlowup_hasCenter_of_one_mem hB hV hN hP hW hJ w hR0 hcR0 hR1 h1
    exact ⟨R', ⟨hR', hc'⟩, fun R'' hR'' => hP.cen_uniq vN.1 hR''.1 hR' hR''.2 hc'⟩

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties
