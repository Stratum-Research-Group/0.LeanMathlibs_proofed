import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ModelFrameNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isOpen_topology_subset_on_tube (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0)
    {c : IdealSheaf k K} (hc : F.IsAdmissibleIdeal F.X c) (hW : F.IsBlowupModel (normalizedBlowup F.X c))
    {O : Set (LocalSeminorm k K)} (hO : @IsOpen _ (modelFrame hI hM F (normalizedBlowup F.X c) hW).topology O) {w0 : LocalSeminorm k K} (hw0 : w0 ∈ O)
    (ht0 : w0 ∈ F.tube F.X) :
    ∃ U : Set (LocalSeminorm k K), @IsOpen _ F.topology U ∧ w0 ∈ U ∧ ∀ w ∈ U, w ∈ F.tube F.X → w ∈ O := by
  classical
  set F1 := modelFrame hI hM F (normalizedBlowup F.X c) hW with hF1
  have hn : O ∈ @nhds _ F1.topology w0 := @IsOpen.mem_nhds _ F1.topology _ _ hO hw0
  have e : @nhds _ F1.topology w0 = ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F1.X J ∧ IsCosupportedIn F1.X J F1.π},
      Filter.comap (idealNorm F1.X J.1) (nhds (idealNorm F1.X J.1 w0)) := by
    show @nhds _ (⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F1.X J ∧ IsCosupportedIn F1.X J F1.π},
      TopologicalSpace.induced (idealNorm F1.X J.1) inferInstance) w0 = _
    rw [nhds_iInf]
    congr 1
    funext J
    exact nhds_induced _ _
  rw [e, Filter.mem_iInf] at hn
  obtain ⟨s, hs, Vs, hVs, hU_eq⟩ := hn
  have key : ∀ i : s, ∃ t : Set ℝ, IsOpen t ∧ idealNorm F1.X i.1.1 w0 ∈ t ∧ idealNorm F1.X i.1.1 ⁻¹' t ⊆ Vs i := by
    intro i
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 (hVs i)
    obtain ⟨t', ht't, ho, hm⟩ := mem_nhds_iff.1 ht
    exact ⟨t', ho, hm, fun x hx => hsub (ht't hx)⟩
  choose t ho hm hsub using key
  have bb : ∀ i : s, ∃ (J'' : IdealSheaf k K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
      ∀ w ∈ F.tube F.X, idealNorm F.X J'' w = idealNorm F.X c w ^ d * idealNorm (normalizedBlowup F.X c) i.1.1 w := by
    intro i
    obtain ⟨J'', d, hq, -, hn⟩ := hM.blowupBlowup K 0 F c i.1.1 hc
      ⟨i.1.2.1, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction.isHomogeneousIdeal_of_zero F i.1.2.1, i.1.2.2⟩
    exact ⟨J'', d, hq, hn⟩
  choose J'' d hq hnorm using bb
  let _ : TopologicalSpace (LocalSeminorm k K) := F.topology
  have hcc : Continuous (idealNorm F.X c) := continuous_idealNorm F hc.1 (cosupportedIn_boundaryIdeal_of_cosupportedIn_pullback hI F hc.2.2)
  have hS0 : IsOpen {w | 0 < idealNorm F.X c w} := isOpen_lt continuous_const hcc
  have hcont : ∀ i : s, ContinuousOn (fun w => idealNorm F.X (J'' i) w / idealNorm F.X c w ^ d i)
      {w | 0 < idealNorm F.X c w} := fun i =>
    ((continuous_idealNorm F (hq i).1 (cosupportedIn_boundaryIdeal_of_cosupportedIn_pullback hI F (hq i).2.2)).continuousOn).div ((hcc.pow (d i)).continuousOn)
      (fun w hw => pow_ne_zero _ (ne_of_gt hw))
  have ratio : ∀ (i : s) (w : LocalSeminorm k K), w ∈ F.tube F.X → 0 < idealNorm F.X c w →
      idealNorm F.X (J'' i) w / idealNorm F.X c w ^ d i = idealNorm F1.X i.1.1 w := by
    intro i w ht hpos
    rw [hnorm i w ht]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hpos.ne')
  have : Finite s := hs.to_subtype
  refine ⟨{w | 0 < idealNorm F.X c w} ∩ ⋂ i : s, ({w | 0 < idealNorm F.X c w} ∩
    (fun w => idealNorm F.X (J'' i) w / idealNorm F.X c w ^ d i) ⁻¹' t i), ?_, ?_, ?_⟩
  · exact hS0.inter (isOpen_iInter_of_finite fun i => (hcont i).isOpen_inter_preimage hS0 (ho i))
  · have hpos : 0 < idealNorm F.X c w0 :=
      hM.pos (hM.self F).1 (CoherentIdeal.isOpenSubspace_self hV F.var) hc.1 hc.2.2 ht0
    refine ⟨hpos, Set.mem_iInter.2 fun i => ⟨hpos, ?_⟩⟩
    show idealNorm F.X (J'' i) w0 / idealNorm F.X c w0 ^ d i ∈ t i
    rw [ratio i w0 ht0 hpos]; exact hm i
  · rintro w ⟨hpos, hw⟩ ht
    rw [hU_eq]
    refine Set.mem_iInter.2 fun i => hsub i ?_
    have h2 := (Set.mem_iInter.1 hw i).2
    show idealNorm F1.X i.1.1 w ∈ t i
    rw [← ratio i w ht hpos]; exact h2

theorem nearSet_of_nearSet_modelFrame_normalizedBlowup (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hP : ValuativePointProperties k) (F : EquivariantBoundaryVariety k K 0)
    {c : IdealSheaf k K} (hc : F.IsAdmissibleIdeal F.X c) (hW : F.IsBlowupModel (normalizedBlowup F.X c)) {V : PointSpace k K} {C : Set (LocalSeminorm k K)}
    (h : IsTubeNeighborhood (modelFrame hI hM F (normalizedBlowup F.X c) hW) V C) : IsTubeNeighborhood F V C := by
  obtain ⟨hCL, O, hO, hCO, hOL⟩ := h
  have hCL' : C ⊆ F.normSphere := by rw [← modelFrame_normSphere hI hM F _ hW hP]; exact hCL
  have key : ∀ w0 ∈ C, ∃ U : Set (LocalSeminorm k K), @IsOpen _ F.topology U ∧ w0 ∈ U ∧
      ∀ w ∈ U, w ∈ F.tube F.X → w ∈ O := fun w0 hw0 =>
    exists_isOpen_topology_subset_on_tube hI hV hM F hc hW hO (hCO hw0) (hCL' hw0).1
  choose U hUo hwU hUO using key
  let _ := F.topology
  refine ⟨hCL', ⋃ (w0) (h : w0 ∈ C), U w0 h,
    isOpen_iUnion fun w0 => isOpen_iUnion fun h => hUo w0 h,
    fun w0 hw0 => Set.mem_iUnion₂.2 ⟨w0, hw0, hwU w0 hw0⟩, ?_⟩
  rintro w ⟨hw, hwL⟩
  obtain ⟨w0, hw0, hwU'⟩ := Set.mem_iUnion₂.1 hw
  have hwL' : w ∈ (modelFrame hI hM F (normalizedBlowup F.X c) hW).normSphere := by rw [modelFrame_normSphere hI hM F _ hW hP]; exact hwL
  rw [← modelFrame_tube hI hM F (normalizedBlowup F.X c) hW]
  exact hOL ⟨hUO w0 hw0 w hwU' hwL.1, hwL'⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame
