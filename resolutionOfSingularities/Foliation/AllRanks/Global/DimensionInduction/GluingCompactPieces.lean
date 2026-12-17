import Foliation.AllRanks.Global.DimensionInduction.InductionOnDimension
import Foliation.Curves.GlobalStep.BoundaryValuationTubes
import Foliation.Curves.GlobalStep.SeminormCentredAtSpecialization

universe u

namespace Foliation.AllRanks.Global.DimensionInduction

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep Statement.RationalCharts LocalGoodness Classical

section gen
variable {k L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field L] [Algebra k L]

theorem mem_open_of_le {W V : Model k L} (hW : IsNormalVariety W) (hV : IsOpenSubspace V W) {R R' : Subalgebra k L}
    (hR : R ∈ V) (hR' : R' ∈ W) (hle : R ≤ R') : R' ∈ V := by
  obtain ⟨A, -, hRA, hAV⟩ := hV.2 R hR
  have hAR : A ≤ R := by
    obtain ⟨p, -, rfl⟩ := hRA
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  exact hAV ((ChartProperties.normalVarietyProperties k).chart_mem hW (hAV.trans hV.1) hR' (hAR.trans hle))

theorem offB_iff_of_isFrameSupportedIdeal {W : Model k L} {β : IdealSheaf k L} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {J : IdealSheaf k L}
    (hJ : IsFrameSupportedIdeal W β J) (R : Subalgebra k L) :
    (R ∈ normalizedBlowup W J ∧ (1 : L) ∈ pullback W β R) ↔ (R ∈ W ∧ (1 : L) ∈ β R) :=
  ((modelProperties k).isVariety_and_modif_of_isModel (FrameOfVariety.isModel_nbl hW hβ hJ)).2.2.2.2.2 R

theorem isNormalizedBlowupModel_nbl_of_isFrameSupportedIdeal {X W : Model k L} {π β : IdealSheaf k L} (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π)
    (hWm : IsNormalizedBlowupModel X π W) (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (hβπ : IsCosupportedIn W β (pullback X π))
    {J : IdealSheaf k L} (hJ : IsFrameSupportedIdeal W β J) : IsNormalizedBlowupModel X π (normalizedBlowup W J) := by
  have hWJ : IsNormalVariety (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1
  obtain ⟨J₀, hJ₀, hc₀, hWeq, hpr⟩ := hWm
  have hOWX : LiesOver W X := by rw [hWeq]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ₀).2.1.1
  have hpiW : IsCoherentIdeal W (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hXv (FrameOfVariety.isOpenIn_self hW) hOWX hπ).1
  have hJpi : IsCosupportedIn W J (pullback X π) := FrameOfVariety.isCosupportedIn_trans hW hβ hJ.1 hpiW hJ.2 hβπ
  have hq1 : (GradedVarietyWithBoundary.ofVariety X hXv π hπ).IsAdmissibleIdeal X J₀ :=
    ⟨hJ₀, trivialGrading_isInvariantIdeal hJ₀, (FrameOfVariety.isCosupportedIn_iff_pull hXv hπ subset_rfl).1 hc₀⟩
  have hq2 : (GradedVarietyWithBoundary.ofVariety X hXv π hπ).IsAdmissibleIdeal (normalizedBlowup X J₀) J := by
    rw [← hWeq]; exact ⟨hJ.1, trivialGrading_isInvariantIdeal hJ.1, hJpi⟩
  obtain ⟨J'', d, hq'', heq, -⟩ := blowupOfBlowupIsBlowup k L 0 (GradedVarietyWithBoundary.ofVariety X hXv π hπ) J₀ J hq1 hq2
  refine ⟨J'', hq''.1, (FrameOfVariety.isCosupportedIn_iff_pull hXv hπ subset_rfl).2 hq''.2.2, ?_, ?_⟩
  · have heq' : normalizedBlowup X J'' = normalizedBlowup (normalizedBlowup X J₀) J := heq
    rw [heq', ← hWeq]
  · intro R' hR'
    obtain ⟨R, hR, hd⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).2.1.1 R' hR'
    obtain ⟨g, hg, hgR⟩ := hpr R hR
    refine ⟨g, hg, ?_⟩
    have hloc : IsLocalSubalgebra R' := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hWJ hR'
    rw [← (ChartProperties.idealSheafAxioms k).pull_pull hXv hW hOWX hloc ⟨R, hR, hd⟩, (ChartProperties.idealSheafAxioms k).pull_at hW hR hloc hd, hgR,
      FrameOfVariety.spanIn_spanIn_of_le hd.1]

theorem exists_point_of_dominates_over_bad [CharZero k] {W : Model k L} {β : IdealSheaf k L} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {ξ : Subalgebra k L}
    (hξ : ξ ∈ W) (h1ξ : (1 : L) ∈ β ξ) {W' : Model k L} (hW'v : IsNormalVariety W') {y R₀ : Subalgebra k L}
    (hy : y ∈ W') (hξ' : ξ ∈ W') (hyξ : y ≤ ξ) (hR₀ : R₀ ∈ W) (hd : Dominates y R₀) (h1R₀ : (1 : L) ∉ β R₀) :
    ∃ w : AnalyticFrameLocus W β, w.pt.R ≤ ξ ∧ w.pt.HasCenter y := by
  obtain ⟨w₀, hw₀R, hw₀c⟩ := existsPtWithSupportCentered k L W' hW'v y ξ hy hξ' hyξ
  have hc₀ : w₀.HasCenter R₀ := FrameOfVariety.centre_of_dominates hw₀c hd
  have hops := (ChartProperties.valuationPointAxioms k).norm_ops hW hβ hβ ⟨R₀, hR₀, hc₀⟩
  have hlt : idealNorm W β w₀ < 1 :=
    lt_of_le_of_ne hops.2.2.2.2.2.1 (fun h => h1R₀ ((hops.2.2.2.2.2.2 R₀ hR₀ hc₀).1 h))
  have hwW : w₀.R ∈ W := by rw [hw₀R]; exact hξ
  have hw1 : (1 : L) ∈ β w₀.R := by rw [hw₀R]; exact h1ξ
  have htube : w₀ ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).tube (GradedVarietyWithBoundary.ofVariety W hW β hβ).space :=
    ⟨hwW, hw1, R₀, hR₀, hc₀⟩
  have hpos : 0 < idealNorm W β w₀ := (modelProperties k).idealNorm_pos (FrameOfVariety.isModel_ofVariety_self hW hβ) (FrameOfVariety.isOpenIn_self hW) hβ
    ((FrameOfVariety.isCosupportedIn_iff_pull hW hβ subset_rfl).1 (FrameOfVariety.isCosupportedIn_self hW hβ)) htube
  obtain ⟨w', hw'L, t, -, hpow, hciff⟩ := FrameOfVariety.exists_isRpow_mem_analyticFrameSet_same_centre hW hβ hwW hw1 ⟨R₀, hR₀, hc₀⟩ hpos hlt
  refine ⟨⟨w', hw'L⟩, ?_, (hciff y).2 hw₀c⟩
  show w'.R ≤ ξ
  rw [hpow.1, hw₀R]

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem one_mem_beta_of_mem_genericOpen [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {R : Subalgebra k K} (hR : R ∈ ff.Vξ) :
    (1 : K) ∈ ff.β R :=
  ⟨R.one_mem, fun R' hR'W hle _ hn => absurd (mem_open_of_le ff.isNormalVariety ff.isOpenIn_adaptedNbhd hR hR'W hle) hn⟩

theorem one_not_mem_beta_of_mem_bad (ff : FrameData K F X π) {R : Subalgebra k K} (hR : R ∈ ff.residualLocus) :
    (1 : K) ∉ ff.β R := fun h =>
  (h.2 R hR.1.1 le_rfl hR.1.2 hR.2).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem listedPieceOfCompactCoverOfInputs : ListedPieceOfCompactCoverOfInputs K F X π := by
  intro hP0 hL3d hL1a hS ff hBne hloc
  haveI : CharZero k := hS.2.1
  haveI := perfectBaseField_of_charZero k
  obtain ⟨hWm, -, hβ, hβπ, -⟩ := (hL1a hS ff).2.2.2 hBne
  haveI : CompactSpace (AnalyticFrameLocus ff.model ff.β) := FrameOfVariety.compactSpace_LT ff.isNormalVariety hβ
  have hKc : IsCompact (pointsInClosure K F X π ff) := (isClosed_setOf_ring_le ff.isNormalVariety hβ ff.hξ).isCompact
  choose! U hUn hUc hUs using hloc

  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover U hUn
  have hfin : ∀ s : Finset (AnalyticFrameLocus ff.model ff.β), (∀ x ∈ s, x ∈ pointsInClosure K F X π ff) → s.Nonempty →
      IsCompact (⋃ x ∈ s, U x) ∧
        ∃ (W' V : Model k K) (La : DivisorList k K), IsListedStructure ff (⋃ x ∈ s, U x) W' V La := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
    | insert a s has ih =>
      intro hsub _
      have ha := hsub a (Finset.mem_insert_self a s)
      rw [Finset.set_biUnion_insert]
      by_cases hs : s.Nonempty
      · obtain ⟨hc, hst⟩ := ih (fun x hx => hsub x (Finset.mem_insert_of_mem hx)) hs
        exact ⟨(hUc a ha).union hc, hP0 hS ff _ _ hBne (hUc a ha) hc (hUs a ha) hst⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        have he : (⋃ x ∈ (∅ : Finset (AnalyticFrameLocus ff.model ff.β)), U x) = ∅ := by simp
        rw [he, Set.union_empty]
        exact ⟨hUc a ha, hUs a ha⟩

  obtain ⟨y, hyB⟩ := hBne
  obtain ⟨w₀, hw₀K, -⟩ := exists_point_of_dominates_over_bad ff.isNormalVariety hβ ff.hξ (one_mem_beta_generic ff) ff.isNormalVariety hyB.1.1 ff.hξ hyB.1.2 hyB.1.1
    ⟨le_rfl, subset_rfl⟩ (one_not_mem_beta_of_mem_bad ff hyB)
  have htne : t.Nonempty := by
    obtain ⟨x, hxt, -⟩ := Set.mem_iUnion₂.1 (hcov hw₀K)
    exact ⟨x, hxt⟩
  obtain ⟨-, W', VK, LaK, -, hBm, hTy, hLP, hnb⟩ := hfin t htK htne
  have hnbK : tube ff.model ff.β VK ∈ nhdsSet (pointsInClosure K F X π ff) := nhdsSet_mono hcov hnb
  obtain ⟨-, hVKo, hVKoff⟩ := hTy.1 ⟨y, hyB⟩
  obtain ⟨J, hJB, hW'eq⟩ := hBm
  have hBm : IsFrameBlowupModel ff.model ff.β W' := ⟨J, hJB, hW'eq⟩
  have hW'v : IsNormalVariety W' := (Seeing.isFrameBlowupModel_isVariety_modif ff.isNormalVariety hBm).1

  have hVξW' : ∀ R ∈ ff.Vξ, R ∈ W' := fun R hR => by
    rw [hW'eq]; exact ((offB_iff_of_isFrameSupportedIdeal ff.isNormalVariety hβ hJB R).2 ⟨ff.isOpenIn_adaptedNbhd.1 hR, one_mem_beta_of_mem_genericOpen ff hR⟩).1
  obtain ⟨D₀, -, -, hLP'⟩ := hL3d hS ff W' VK ff.Vξ LaK ⟨y, hyB⟩ hBm hVKo ⟨subset_rfl, ff.isOpenIn_adaptedNbhd.2⟩ hLP
  have hVo : IsOpenSubspace (VK ∪ ff.Vξ) W' := by
    refine ⟨Set.union_subset hVKo.1 hVξW', fun R hR => ?_⟩
    rcases hR with hR | hR
    · obtain ⟨A, hA, h1, h2⟩ := hVKo.2 R hR
      exact ⟨A, hA, h1, h2.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, h1, h2⟩ := ff.isOpenIn_adaptedNbhd.2 R hR
      exact ⟨A, hA, h1, h2.trans Set.subset_union_right⟩
  refine ⟨W', VK ∪ ff.Vξ, ⟨LaK.length, D₀, LaK.order⟩, ?_, generic_mem_of_isFrameBlowupModel ff hBm,
    ⟨fun _ => ⟨hBm, hVo, fun R hR hno => ?_⟩, fun h => absurd h (Set.nonempty_iff_ne_empty.1 ⟨y, hyB⟩)⟩,
    hLP', fun R' hR' hle => ?_⟩
  · rw [hW'eq]
    exact isNormalizedBlowupModel_nbl_of_isFrameSupportedIdeal hS.2.2.2.2.1 hS.2.2.2.2.2.2.1 hWm ff.isNormalVariety hβ hβπ hJB
  · rcases hR with hR | hR
    · exact hVKoff R hR hno
    · exact hR
  · by_cases hOB : ff.IsOverResidualLocus R'
    · obtain ⟨R₀, hR₀, hd⟩ := (Seeing.isFrameBlowupModel_isVariety_modif ff.isNormalVariety hBm).2.1 R' hR'
      have h1R₀ : (1 : K) ∉ ff.β R₀ := fun h => hOB (Submodule.subset_span ⟨R₀, hR₀, hd, h⟩)
      obtain ⟨w, hwK, hwc⟩ := exists_point_of_dominates_over_bad ff.isNormalVariety hβ ff.hξ (one_mem_beta_generic ff) hW'v hR' (generic_mem_of_isFrameBlowupModel ff hBm) hle
        hR₀ hd h1R₀
      obtain ⟨R, hRV, hcR⟩ := subset_of_mem_nhdsSet hnbK hwK
      have hRR : R = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hW'v (hVKo.1 hRV) hR' hcR hwc
      exact Or.inl (hRR ▸ hRV)
    · have h1 : (1 : K) ∈ pullback ff.model ff.β R' := not_not.1 hOB
      rw [hW'eq] at hR'
      obtain ⟨hRW, h1R⟩ := (offB_iff_of_isFrameSupportedIdeal ff.isNormalVariety hβ hJB R').1 ⟨hR', h1⟩
      refine Or.inr ?_
      by_contra hn
      exact one_not_mem_beta_of_mem_bad ff ⟨⟨hRW, hle⟩, hn⟩ h1R

end Foliation.AllRanks.Global.DimensionInduction
