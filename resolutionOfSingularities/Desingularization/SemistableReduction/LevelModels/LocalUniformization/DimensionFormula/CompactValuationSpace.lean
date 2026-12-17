import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealNormTopology
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem tube_mono {j} {F : EquivariantVarietyWithBoundary vk K j} {V V' : ModelSpace vk K} (h : V ⊆ V') : F.tube V ⊆ F.tube V' := by
  rintro w ⟨hX, h1, R, hR, c⟩
  exact ⟨hX, h1, R, h hR, c⟩

theorem normalizedTube_inter_tube_empty {j} (F : EquivariantVarietyWithBoundary vk K j) : F.normalizedTube ∩ F.tube (∅ : ModelSpace vk K) = ∅ := by
  ext w
  simp [EquivariantVarietyWithBoundary.tube]

theorem isCompact_normalizedTube_inter_tube (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hm : ModelProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j}
    {W V : ModelSpace vk K} (hM : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W) : @IsCompact _ F.normTopology (F.normalizedTube ∩ F.tube V) := by
  letI := F.normTopology
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [normalizedTube_inter_tube_empty]
    exact isCompact_empty
  obtain ⟨hWv, -⟩ := hm.var hM
  obtain ⟨s, hs, -, hsc, hVe⟩ := (hv.openVar K V W hWv hVW hne).1
  have hsub : ∀ A ∈ s, spec A ⊆ V := fun A hA => by
    rw [hVe]
    exact Set.subset_biUnion_of_mem (u := spec) hA
  have e : F.normalizedTube ∩ F.tube V = ⋃ A ∈ s, F.normalizedTube ∩ F.tube (spec A) := by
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
    compactChartTubes_of_modelProperties vk hv hi hp hm hM (hsc A hA) ((hsub A hA).trans hVW.1)

theorem continuousOn_idealNorm_of_isOpenSubspace (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hm : ModelProperties vk) (hsep : TubePointsSeparated vk) {j}
    {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} {J : IdealSheaf vk K} (hM : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W)
    (hJ : IsCoherentIdealSheaf V J) : @ContinuousOn _ _ F.normTopology _ (idealNorm V J) (F.normalizedTube ∩ F.tube V) := by
  letI := F.normTopology
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [normalizedTube_inter_tube_empty]
    exact continuousOn_empty _
  obtain ⟨hWv, -⟩ := hm.var hM
  have hVv := hv.openVar K V W hWv hVW hne
  obtain ⟨s, hs, -, hsc, hVe⟩ := hVv.1
  have hsub : ∀ A ∈ s, spec A ⊆ V := fun A hA => by
    rw [hVe]
    exact Set.subset_biUnion_of_mem (u := spec) hA
  haveI : Finite s := hs.to_subtype
  refine continuousOn_of_finite_compact_cover hv hi hm hsep Set.inter_subset_left (fun A : s => F.normalizedTube ∩ F.tube (spec A.1))
    (fun A => Set.inter_subset_inter_right _ (tube_mono (hsub A.1 A.2))) ?_
    (fun A => compactChartTubes_of_modelProperties vk hv hi hp hm hM (hsc A.1 A.2) ((hsub A.1 A.2).trans hVW.1)) (fun A => ?_)
  · rintro w ⟨hL, hX, h1, R, hR, c⟩
    rw [hVe] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, hA, hRA⟩ := hR
    exact Set.mem_iUnion.2 ⟨⟨A, hA⟩, hL, hX, h1, R, hRA, c⟩
  · obtain ⟨T, hT, hTA, ⟨f0, hf0, -⟩, hTe⟩ := hJ A.1 (hsc A.1 A.2) (hsub A.1 A.2)
    have hne' : hT.toFinset.Nonempty := ⟨f0, hT.mem_toFinset.2 hf0⟩
    have key : ∀ w ∈ F.normalizedTube ∩ F.tube (spec A.1),
        idealNorm V J w = hT.toFinset.sup' hne' (fun t => w.v t) := by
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
    exact ContinuousOn.finset_sup'_apply (f := fun t (w : SeminormPoint vk K) => w.v t) hne' fun t ht =>
      continuousOn_eval_of_mem_chart hv hi hp hm hsep hM (hsc A.1 A.2) ((hsub A.1 A.2).trans hVW.1) (hTA (hT.mem_toFinset.1 ht))

theorem continuousOn_idealNorm_of_isAdmissibleBlowup (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hm : ModelProperties vk) (hsep : TubePointsSeparated vk) {j}
    {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K} {J : IdealSheaf vk K} (hM : F.IsAdmissibleBlowup W) (hJ : IsCoherentIdealSheaf W J) :
    @ContinuousOn _ _ F.normTopology _ (idealNorm W J) F.normalizedTube := by
  obtain ⟨hWv, -, -, -, htube, -⟩ := hm.var hM
  have h := continuousOn_idealNorm_of_isOpenSubspace hv hi hp hm hsep hM (isOpenSubspace_self hv hWv) hJ
  have e : F.normalizedTube ∩ F.tube W = F.normalizedTube := Set.inter_eq_left.2 fun w hw => htube ▸ hw.1
  rwa [e] at h

theorem valuationSpaceCompact (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hm : ModelProperties vk) (hsep : TubePointsSeparated vk) : ValuationSpaceCompact vk := by
  intro K _ _ j F
  letI := F.normTopology
  have hX : F.IsAdmissibleBlowup F.X := (hm.self F).1
  have hXX := isOpenSubspace_self hv F.var
  refine ⟨?_, ?_, ?_⟩
  · have := isCompact_normalizedTube_inter_tube hv hi hp hm hX hXX
    rwa [Set.inter_eq_left.2 (by intro w hw; exact hw.1)] at this
  · intro w hw w' hw' h
    exact eq_of_idealNorms_eq hv hi hm hsep hw hw' (h.map (continuous_idealNorms F)).eq
  · intro W V hM hVW
    haveI := hausdorff_of_subset_normalizedTube hv hi hm hsep (F := F) (S := F.normalizedTube) subset_rfl
    refine IsCompact.isClosed (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe]
    exact isCompact_normalizedTube_inter_tube hv hi hp hm hM hVW

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology
