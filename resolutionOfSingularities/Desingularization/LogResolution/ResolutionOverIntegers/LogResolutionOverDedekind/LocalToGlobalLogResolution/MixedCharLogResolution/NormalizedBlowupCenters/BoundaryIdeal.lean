import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.AdmissibleIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.IntegralClosurePowers
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.BlowupModelProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Submodule
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j}

theorem isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) {J : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.X J) : IsNormalVariety (normalizedBlowup F.X J) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup F.X J) ∧ IsModification (normalizedBlowup F.X J) F.X ∧
      F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X F.π) ∧ F.tube (normalizedBlowup F.X J) = F.tube F.X ∧
      ∀ R, (R ∈ normalizedBlowup F.X J ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R) := by
  obtain ⟨v1, v2, -, v4, v5⟩ := hN2.normalizedBlowup_isNormalVariety K j F F.X J F.var F.inv hJ.1 hJ.2.1
  have md := (hN.var F.var hJ.1).2.1
  have pq := hI.pull_idl (W := F.X) (W' := normalizedBlowup F.X J) (J := F.π) F.var (isOpenSubspace_self_of_isNormalVariety v1) md.1 F.idl
  refine ⟨v1, v2, md, ⟨pq.1, pq.2.2 F.G F.inv v2 F.πinv, isCosupportedIn_self (isOpenSubspace_self_of_isNormalVariety v1) pq.1⟩, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨h1, h2, R, hR, c⟩
      obtain ⟨R0, h0, d⟩ := md.1 R hR
      exact ⟨h1, h2, R0, h0, isCentredAt_of_dominates c d⟩
    · rintro ⟨h1, h2, R, hR, c⟩
      obtain ⟨R', ⟨a, b⟩, -⟩ := v5 w ⟨R, hR, c⟩ ⟨w.R, h1, rfl, one_mem_of_one_mem_boundaryIdeal hJ h1 h2⟩
      exact ⟨h1, h2, R', a, b⟩
  · intro R; constructor
    · rintro ⟨hR, h1⟩
      obtain ⟨R0, h0, d⟩ := md.1 R hR
      have hl := isLocalSubalgebra_of_isNormalVariety hB v1 hR
      rw [hI.pull_at (J := F.π) F.var h0 hl d] at h1
      have o : (1 : K) ∈ F.π R0 := by
        by_contra hn
        have s : F.π R0 ⊆ nonUnitsIn R := fun f hf => d.2 ⟨subset_of_isCoherentIdeal (isOpenSubspace_self_of_isNormalVariety F.var) F.idl h0 hf,
          fun u => hn (one_mem_of_isUnitIn_mem (spanIn_eq_self_of_isCoherentIdeal (isOpenSubspace_self_of_isNormalVariety F.var) F.idl h0) hf u)⟩
        have h3 : (1 : K) ∈ nonUnitsIn R := by rw [← hB.nonU_add hl]; exact span_mono s h1
        exact h3.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
      have e : R = R0 := hV.dom_eq v1 hR (v4 R0 h0 (one_mem_of_one_mem_boundaryIdeal hJ h0 o)) hl (dominates_refl R) d
      rw [e]; exact ⟨h0, o⟩
    · rintro ⟨hR, h1⟩
      exact ⟨v4 R hR (one_mem_of_one_mem_boundaryIdeal hJ hR h1), one_mem_pullback_of_one_mem_boundaryIdeal hR h1⟩

theorem isCosupportedIn_boundaryIdeal (hI : IdealSheafAxioms k) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) : IsCosupportedIn F.X J F.π := fun R hR => by
  have := hJ.2.2 R hR; rwa [hI.pull_self F.var F.idl hR] at this

theorem isBlowupModel_space_and_isAdmissibleIdeal_boundaryIdeal (hI : IdealSheafAxioms k) (hN2 : NormalizedBlowupUniversalProperties k) (F : EquivariantBoundaryVariety k K j) : F.IsBlowupModel F.X ∧ F.IsAdmissibleIdeal F.X F.π :=
  ⟨spaceIsBlowupModel_of_normalizedBlowup hN2.normalizedBlowup_isNormalVariety K j F, F.idl, F.πinv, fun R hR => by
    rw [hI.pull_self F.var F.idl hR]; exact isCosupportedIn_self (isOpenSubspace_self_of_isNormalVariety F.var) F.idl R hR⟩

theorem existsUnique_isCentredAt_of_mem_tube (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hPt : LocalSeminormProperties k)
    {W : PointSpace k K} {w : LocalSeminorm k K} (hW : F.IsBlowupModel W) (hw : w ∈ F.tube F.X) : ∃! R, R ∈ W ∧ w.IsCentredAt R := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨v1, -, -, -, te, -⟩ := isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  rw [← te] at hw
  obtain ⟨-, -, R, hR, c⟩ := hw
  exact ⟨R, ⟨hR, c⟩, fun R' ⟨h', c'⟩ => hPt.cen_uniq v1 h' hR c' c⟩

theorem toFun_pos_of_point_eq_top {w : LocalSeminorm k K} (wt : w.R = ⊤) {f : K} (f0 : f ≠ 0) : 0 < w.v f := by
  have hm : f ∈ w.R := by rw [wt]; exact Algebra.mem_top
  have : w.v f ≠ 0 := fun h => ((w.supp f hm).1 h) ⟨hm, f0, by rw [wt]; exact Algebra.mem_top⟩
  exact lt_of_le_of_ne (w.nonneg f) (Ne.symm this)

theorem exists_isCentredAt_of_mem_isBlowupModel (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hPt : LocalSeminormProperties k)
    (hVT : ValuativeCriterion k) {W : PointSpace k K} {R} (hW : F.IsBlowupModel W) (hR : R ∈ W) :
    (∃ w ∈ F.tube F.X, w.R = ⊤ ∧ w.IsCentredAt R) ∧ ((1 : K) ∉ pullback F.X F.π R → ∃ w ∈ F.normSphere, w.R = ⊤ ∧ w.IsCentredAt R) := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨v1, -, md, -⟩ := isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  obtain ⟨w, wt, c⟩ := hVT.ex (isChartPoint_of_isNormalVariety v1 hR)
  obtain ⟨R0, h0, d⟩ := md.1 R hR
  have c0 := isCentredAt_of_dominates c d
  have top1 : (1 : K) ∈ F.π w.R := by rw [wt]; exact one_mem_top_of_isCoherentIdeal hV F.var F.idl
  have tX : w ∈ F.tube F.X := ⟨by rw [wt]; exact hV.top F.var, top1, R0, h0, c0⟩
  refine ⟨⟨w, tX, wt, c⟩, fun hn => ?_⟩
  obtain ⟨T, tf, tsub, ⟨f, hfT, f0⟩, e⟩ := exists_finite_generators_eq_spanIn (isOpenSubspace_self_of_isNormalVariety F.var) F.idl h0
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hPt.norm (J := F.π) F.var h0 c0 tf ⟨f, hfT⟩ tsub e
  have pos : 0 < idealNorm F.X F.π w :=
    lt_of_lt_of_le (toFun_pos_of_point_eq_top wt f0) (hle f (by rw [e]; exact subset_span hfT))
  have lt1 : idealNorm F.X F.π w < 1 := by
    rw [hg]
    have gπ : g ∈ F.π R0 := by rw [e]; exact subset_span hgT
    refine (c0.2 g (tsub hgT)).2.2 fun u => hn ?_
    exact subset_span ⟨R0, h0, d, one_mem_of_isUnitIn_mem (spanIn_eq_self_of_isCoherentIdeal (isOpenSubspace_self_of_isNormalVariety F.var) F.idl h0) gπ u⟩
  have ln := Real.log_neg pos lt1
  obtain ⟨w', ⟨pw1, -⟩, pc, pn⟩ := hPt.pow w (-1 / Real.log (idealNorm F.X F.π w)) (div_pos_of_neg_of_neg (by norm_num) ln)
  have pn' := pn F.X F.π F.var F.idl
  rw [Real.rpow_def_of_pos pos, mul_div_assoc', mul_neg_one, neg_div, div_self ln.ne] at pn'
  refine ⟨w', ⟨⟨by rw [pw1, wt]; exact hV.top F.var, by rw [pw1]; exact top1, R0, h0, (pc R0).2 c0⟩, pn'⟩,
    pw1.trans wt, (pc R).2 c⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.BlowupModelProperties
