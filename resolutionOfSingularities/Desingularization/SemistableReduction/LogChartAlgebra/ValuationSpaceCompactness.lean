import Desingularization.SemistableReduction.LogChartAlgebra.NormFamilyTopology
namespace Desingularization.SemistableReduction.BirationalAlgebra.TubeTopology

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms

universe u

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem tube_mono {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V V' : Desingularization.LogRegularModels.Model k K} (h : V ⊆ V') : F.tube V ⊆ F.tube V' := by
  rintro w ⟨hX, h1, R, hR, c⟩
  exact ⟨hX, h1, R, h hR, c⟩

theorem inter_tube_empty {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : F.link ∩ F.tube (∅ : Desingularization.LogRegularModels.Model k K) = ∅ := by
  ext w
  simp [Desingularization.LogRegularModels.TorusInvariantPair.tube]

theorem isCompact_inter_tube_of_isModel_of_isOpenIn (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : NormalizedBlowupModelProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {W V : Desingularization.LogRegularModels.Model k K} (hM : F.IsNormalizedBlowupModel W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) : @IsCompact _ F.normTopology (F.link ∩ F.tube V) := by
  letI := F.normTopology
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [inter_tube_empty]
    exact isCompact_empty
  obtain ⟨hWv, -⟩ := hm.var hM
  obtain ⟨s, hs, -, hsc, hVe⟩ := (hv.openVar K V W hWv hVW hne).1
  have hsub : ∀ A ∈ s, Desingularization.LogRegularModels.spec A ⊆ V := fun A hA => by
    rw [hVe]
    exact Set.subset_biUnion_of_mem (u := Desingularization.LogRegularModels.spec) hA
  have e : F.link ∩ F.tube V = ⋃ A ∈ s, F.link ∩ F.tube (Desingularization.LogRegularModels.spec A) := by
    ext w
    constructor
    · rintro ⟨hL, hX, h1, R, hR, c⟩
      rw [hVe] at hR
      simp only [Set.mem_iUnion] at hR
      obtain ⟨A, hA, hRA⟩ := hR
      exact Set.mem_biUnion hA ⟨hL, hX, h1, R, hRA, c⟩
    · intro hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨A, hA, hL, hX, h1, R, hRA, c⟩ := hw
      exact ⟨hL, hX, h1, R, hsub A hA hRA, c⟩
  rw [e]
  exact hs.isCompact_biUnion fun A hA =>
    isCompactCentredOnChart_of_normalizedBlowupModelProperties k hv hi hp hm hM (hsc A hA) ((hsub A hA).trans hVW.1)

theorem continuousOn_idealNorm_inter_tube_of_isModel_of_isOpenIn (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : NormalizedBlowupModelProperties k) (hsep : TubePointsSeparatedByIdealNorms k) {j}
    {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hM : F.IsNormalizedBlowupModel W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W)
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) : @ContinuousOn _ _ F.normTopology _ (Desingularization.LogRegularModels.idealNorm V J) (F.link ∩ F.tube V) := by
  letI := F.normTopology
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [inter_tube_empty]
    exact continuousOn_empty _
  obtain ⟨hWv, -⟩ := hm.var hM
  have hVv := hv.openVar K V W hWv hVW hne
  obtain ⟨s, hs, -, hsc, hVe⟩ := hVv.1
  have hsub : ∀ A ∈ s, Desingularization.LogRegularModels.spec A ⊆ V := fun A hA => by
    rw [hVe]
    exact Set.subset_biUnion_of_mem (u := Desingularization.LogRegularModels.spec) hA
  haveI : Finite s := hs.to_subtype
  refine continuousOn_of_finite_compact_cover hv hi hm hsep Set.inter_subset_left (fun A : s => F.link ∩ F.tube (Desingularization.LogRegularModels.spec A.1))
    (fun A => Set.inter_subset_inter_right _ (tube_mono (hsub A.1 A.2))) ?_
    (fun A => isCompactCentredOnChart_of_normalizedBlowupModelProperties k hv hi hp hm hM (hsc A.1 A.2) ((hsub A.1 A.2).trans hVW.1))
    (fun A => ?_)
  · rintro w ⟨hL, hX, h1, R, hR, c⟩
    rw [hVe] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, hA, hRA⟩ := hR
    exact Set.mem_iUnion.2 ⟨⟨A, hA⟩, hL, hX, h1, R, hRA, c⟩
  · obtain ⟨T, hT, hTA, ⟨f0, hf0, -⟩, hTe⟩ := hJ A.1 (hsc A.1 A.2) (hsub A.1 A.2)
    have hne' : hT.toFinset.Nonempty := ⟨f0, hT.mem_toFinset.2 hf0⟩
    have key : ∀ w ∈ F.link ∩ F.tube (Desingularization.LogRegularModels.spec A.1),
        Desingularization.LogRegularModels.idealNorm V J w = hT.toFinset.sup' hne' (fun t => w.v t) := by
      rintro w ⟨-, -, -, R, hR, c⟩
      obtain ⟨⟨g, hg, e⟩, hle⟩ := hp.norm (J := J) hVv (hsub A.1 A.2 hR) c hT ⟨f0, hf0⟩
        (fun x hx => le_of_mem_spec hR (hTA hx)) (hTe R hR)
      apply le_antisymm
      · rw [e]
        exact Finset.le_sup' (fun t => w.v t) (hT.mem_toFinset.2 hg)
      · refine Finset.sup'_le _ _ fun t ht => hle t ?_
        rw [hTe R hR]
        exact Submodule.subset_span (hT.mem_toFinset.1 ht)
    refine ContinuousOn.congr ?_ key
    exact ContinuousOn.finset_sup'_apply (f := fun t (w : Desingularization.LogRegularModels.SeminormPoint k K) => w.v t) hne' fun t ht =>
      continuousOn_apply_of_mem_chart hv hi hp hm hsep hM (hsc A.1 A.2) ((hsub A.1 A.2).trans hVW.1)
        (hTA (hT.mem_toFinset.1 ht))

theorem continuousOn_idealNorm_of_isModel (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : NormalizedBlowupModelProperties k) (hsep : TubePointsSeparatedByIdealNorms k) {j}
    {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hM : F.IsNormalizedBlowupModel W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) :
    @ContinuousOn _ _ F.normTopology _ (Desingularization.LogRegularModels.idealNorm W J) F.link := by
  obtain ⟨hWv, -, -, -, htube, -⟩ := hm.var hM
  have h := continuousOn_idealNorm_inter_tube_of_isModel_of_isOpenIn hv hi hp hm hsep hM (isOpenIn_self hv hWv) hJ
  have e : F.link ∩ F.tube W = F.link := Set.inter_eq_left.2 fun w hw => htube ▸ hw.1
  rwa [e] at h

theorem valuationSpaceCompact_of_tubePointsSeparated (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : NormalizedBlowupModelProperties k) (hsep : TubePointsSeparatedByIdealNorms k) :
    ValuationSpaceCompact k := by
  intro K _ _ j F
  letI := F.normTopology
  have hX : F.IsNormalizedBlowupModel F.X := (hm.self F).1
  have hXX := isOpenIn_self hv F.var
  refine ⟨?_, ?_, ?_⟩
  · have := isCompact_inter_tube_of_isModel_of_isOpenIn hv hi hp hm hX hXX
    rwa [Set.inter_eq_left.2 (by intro w hw; exact hw.1)] at this
  · intro w hw w' hw' h
    exact eq_of_normFamily_eq hv hi hm hsep hw hw' (h.map (continuous_normFamily F)).eq
  · intro W V hM hVW
    haveI := hausdorffSpace_subtype_of_subset hv hi hm hsep (F := F) (S := F.link) subset_rfl
    refine IsCompact.isClosed (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe]
    exact isCompact_inter_tube_of_isModel_of_isOpenIn hv hi hp hm hM hVW

end Desingularization.SemistableReduction.BirationalAlgebra.TubeTopology
