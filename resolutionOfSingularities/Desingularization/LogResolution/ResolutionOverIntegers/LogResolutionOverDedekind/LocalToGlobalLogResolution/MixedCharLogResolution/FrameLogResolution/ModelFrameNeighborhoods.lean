import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ModelFrame
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BumpFunctions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isOpen_modelFrame_subset_of_isCentredAt (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hP : ValuativePointProperties k) (F : EquivariantBoundaryVariety k K 0)
    {W : PointSpace k K} (hW : F.IsBlowupModel W)
    {U : Set (LocalSeminorm k K)} (hU : @IsOpen _ F.topology U) {w0 : LocalSeminorm k K} (hw0 : w0 ∈ U)
    (hc0 : ∃ R ∈ W, w0.IsCentredAt R) :
    ∃ U' : Set (LocalSeminorm k K), @IsOpen _ (modelFrame hI hM F W hW).topology U' ∧ w0 ∈ U' ∧
      ∀ w ∈ U', (∃ R ∈ W, w.IsCentredAt R) → w ∈ U := by
  classical
  have hn : U ∈ @nhds _ F.topology w0 := @IsOpen.mem_nhds _ F.topology _ _ hU hw0
  have e : @nhds _ F.topology w0 = ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
      Filter.comap (idealNorm F.X J.1) (nhds (idealNorm F.X J.1 w0)) := by
    show @nhds _ (⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
      TopologicalSpace.induced (idealNorm F.X J.1) inferInstance) w0 = _
    rw [nhds_iInf]
    congr 1
    funext J
    exact nhds_induced _ _
  rw [e, Filter.mem_iInf] at hn
  obtain ⟨s, hs, Vs, hVs, hU_eq⟩ := hn
  have key : ∀ i : s, ∃ t : Set ℝ, IsOpen t ∧ idealNorm F.X i.1.1 w0 ∈ t ∧
      idealNorm F.X i.1.1 ⁻¹' t ⊆ Vs i := by
    intro i
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 (hVs i)
    obtain ⟨t', ht't, ho, hm⟩ := mem_nhds_iff.1 ht
    exact ⟨t', ho, hm, fun x hx => hsub (ht't hx)⟩
  choose t ho hm hsub using key
  have hnorm : ∀ (i : s) (w : LocalSeminorm k K), (∃ R ∈ W, w.IsCentredAt R) →
      idealNorm W (pullback F.X i.1.1) w = idealNorm F.X i.1.1 w := fun i w hc =>
    hP.norm_pull F.var (hM.var hW).1 (hM.var hW).2.2.1.1 i.1.2.1 hc
  have hmem : ∀ i : s, IsCoherentIdeal W (pullback F.X i.1.1) ∧
      IsCosupportedIn W (pullback F.X i.1.1) (pullback F.X F.π) := fun i =>
    have h := hI.pull_idl F.var (CoherentIdeal.isOpenSubspace_self hV (hM.var hW).1) (hM.var hW).2.2.1.1 i.1.2.1
    ⟨h.1, h.2.1 F.π i.1.2.2⟩
  refine ⟨⋂ i : s, idealNorm W (pullback F.X i.1.1) ⁻¹' t i, ?_, ?_, ?_⟩
  · have : Finite s := hs.to_subtype
    refine @isOpen_iInter_of_finite _ _ (modelFrame hI hM F W hW).topology _ _ fun i => ?_
    have hle : (modelFrame hI hM F W hW).topology ≤
        TopologicalSpace.induced (idealNorm W (pullback F.X i.1.1)) inferInstance :=
      iInf_le (fun J : {J : IdealSheaf k K // IsCoherentIdeal (modelFrame hI hM F W hW).X J ∧
        IsCosupportedIn (modelFrame hI hM F W hW).X J (modelFrame hI hM F W hW).π} =>
          TopologicalSpace.induced (idealNorm (modelFrame hI hM F W hW).X J.1) inferInstance)
        ⟨_, hmem i⟩
    exact TopologicalSpace.le_def.1 hle _ (isOpen_induced (ho i))
  · refine Set.mem_iInter.2 fun i => ?_
    show idealNorm _ _ w0 ∈ t i
    rw [hnorm i w0 hc0]
    exact hm i
  · intro w hw hc
    rw [hU_eq]
    refine Set.mem_iInter.2 fun i => hsub i ?_
    show idealNorm F.X _ w ∈ t i
    rw [← hnorm i w hc]
    exact Set.mem_iInter.1 hw i

theorem nearSet_modelFrame_of_nearSet (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hP : ValuativePointProperties k) (F : EquivariantBoundaryVariety k K 0)
    {W : PointSpace k K} (hW : F.IsBlowupModel W) {V : PointSpace k K} {C : Set (LocalSeminorm k K)} (h : IsTubeNeighborhood F V C) :
    IsTubeNeighborhood (modelFrame hI hM F W hW) V C := by
  obtain ⟨hCL, O, hO, hCO, hOL⟩ := h
  have key : ∀ w0 ∈ C, ∃ U' : Set (LocalSeminorm k K), @IsOpen _ (modelFrame hI hM F W hW).topology U' ∧ w0 ∈ U' ∧
      ∀ w ∈ U', (∃ R ∈ W, w.IsCentredAt R) → w ∈ O := fun w0 hw0 =>
    exists_isOpen_modelFrame_subset_of_isCentredAt hI hV hM hP F hW hO (hCO hw0) (exists_isCentredAt_of_mem_normSphere hI hM F W hW (hCL hw0))
  choose U' hU'o hwU' hU'O using key
  let _ := (modelFrame hI hM F W hW).topology
  refine ⟨by rw [modelFrame_normSphere hI hM F W hW hP]; exact hCL, ⋃ (w0) (h : w0 ∈ C), U' w0 h,
    isOpen_iUnion fun w0 => isOpen_iUnion fun h => hU'o w0 h,
    fun w0 hw0 => Set.mem_iUnion₂.2 ⟨w0, hw0, hwU' w0 hw0⟩, ?_⟩
  rintro w ⟨hw, hwL⟩
  obtain ⟨w0, hw0, hwU⟩ := Set.mem_iUnion₂.1 hw
  have hwL' : w ∈ F.normSphere := by rw [← modelFrame_normSphere hI hM F W hW hP]; exact hwL
  rw [modelFrame_tube]
  exact hOL ⟨hU'O w0 hw0 w hwU (exists_isCentredAt_of_mem_normSphere hI hM F W hW hwL'), hwL'⟩

theorem continuous_idealNorm (F : EquivariantBoundaryVariety k K 0) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J) (hJc : IsCosupportedIn F.X J F.π) :
    @Continuous _ _ F.topology _ (idealNorm F.X J) := by
  letI := F.topology
  exact continuous_iff_le_induced.2
    (iInf_le (fun J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π} =>
      TopologicalSpace.induced (idealNorm F.X J.1) inferInstance) ⟨J, hJ, hJc⟩)

theorem cosupportedIn_boundaryIdeal_of_cosupportedIn_pullback (hI : IdealSheafProperties k) (F : EquivariantBoundaryVariety k K 0) {J : IdealSheaf k K}
    (h : IsCosupportedIn F.X J (pullback F.X F.π)) :
    IsCosupportedIn F.X J F.π := fun R hR => by
  rw [← hI.pull_self F.var F.idl hR]
  exact h R hR

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame
