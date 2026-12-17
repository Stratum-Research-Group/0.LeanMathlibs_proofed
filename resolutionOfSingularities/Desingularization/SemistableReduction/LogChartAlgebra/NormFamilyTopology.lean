import Desingularization.SemistableReduction.LogChartAlgebra.TubeCompactRange
namespace Desingularization.SemistableReduction.BirationalAlgebra.TubeTopology
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

abbrev NormIndex {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) := {J : Desingularization.LogRegularModels.IdealSheaf k K // Desingularization.LogRegularModels.IsCoherentIdeal F.X J ∧ Desingularization.LogRegularModels.IsCosupportedIn F.X J F.π}

noncomputable def normFamily {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (w : Desingularization.LogRegularModels.SeminormPoint k K) : NormIndex F → ℝ := fun J => Desingularization.LogRegularModels.idealNorm F.X J.1 w

theorem continuous_normFamily {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : @Continuous _ _ F.normTopology _ (normFamily F) := by
  letI := F.normTopology
  refine continuous_pi fun J => ?_
  exact continuous_iInf_dom (i := J) continuous_induced_dom

theorem isOpenIn_self (hv : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem eq_of_normFamily_eq (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : NormalizedBlowupModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.link) (hw' : w' ∈ F.link) (h : normFamily F w = normFamily F w') : w = w' := by
  refine hs (hm.self F).1 (isOpenIn_self hv F.var) hw.1 hw'.1 ?_ ?_
  · rw [hw.2]; exact (Real.exp_lt_exp.2 (by norm_num : (-1:ℝ) < 0)).trans_eq Real.exp_zero
  · intro J hJ hc
    have hc' : Desingularization.LogRegularModels.IsCosupportedIn F.X J F.π := fun R hR => by
      have := hc R hR; rwa [hi.pull_self F.var F.idl hR] at this
    exact congrFun h ⟨J, hJ, hc'⟩

theorem hausdorffSpace_subtype_of_subset (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : NormalizedBlowupModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {S : Set (Desingularization.LogRegularModels.SeminormPoint k K)}
    (hS : S ⊆ F.link) : @T2Space S (@instTopologicalSpaceSubtype _ _ F.normTopology) := by
  letI := F.normTopology
  exact T2Space.of_injective_continuous (f := fun x : S => normFamily F x.1)
    (fun x y h => Subtype.ext (eq_of_normFamily_eq hv hi hm hs (hS x.2) (hS y.2) h)) ((continuous_normFamily F).comp continuous_subtype_val)

theorem continuousOn_range_of_continuous_comp (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : NormalizedBlowupModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] {Φ : M → Desingularization.LogRegularModels.SeminormPoint k K} (hΦ : @Continuous _ _ _ F.normTopology Φ) {P : Set (Desingularization.LogRegularModels.SeminormPoint k K)}
    (hP : Set.range Φ = P) (hPL : P ⊆ F.link) {g : Desingularization.LogRegularModels.SeminormPoint k K → ℝ} (hg : Continuous (g ∘ Φ)) :
    @ContinuousOn _ _ F.normTopology _ g P := by
  letI := F.normTopology
  haveI := hausdorffSpace_subtype_of_subset hv hi hm hs hPL
  let Ψ : M → P := fun m => ⟨Φ m, hP ▸ Set.mem_range_self m⟩
  have hc : Continuous Ψ := hΦ.subtype_mk _
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨x, hx⟩; rw [← hP] at hx; obtain ⟨m, rfl⟩ := hx; exact ⟨m, rfl⟩
  have hq := hc.isClosedMap.isQuotientMap hc hsurj
  rw [continuousOn_iff_continuous_domRestrict]
  exact hq.continuous_iff.2 hg

theorem continuousOn_of_finite_compact_cover (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : NormalizedBlowupModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {S : Set (Desingularization.LogRegularModels.SeminormPoint k K)}
    (hSL : S ⊆ F.link) {ι : Type*} [Finite ι] (P : ι → Set (Desingularization.LogRegularModels.SeminormPoint k K)) (hP : ∀ i, P i ⊆ S) (hcov : S ⊆ ⋃ i, P i)
    (hc : ∀ i, @IsCompact _ F.normTopology (P i)) {g : Desingularization.LogRegularModels.SeminormPoint k K → ℝ} (hg : ∀ i, @ContinuousOn _ _ F.normTopology _ g (P i)) :
    @ContinuousOn _ _ F.normTopology _ g S := by
  letI := F.normTopology
  haveI := hausdorffSpace_subtype_of_subset hv hi hm hs hSL
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite (fun i => ((↑) : S → Desingularization.LogRegularModels.SeminormPoint k K) ⁻¹' P i)).continuous ?_ (fun i => ?_)
    (fun i => ?_)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (hcov x.2)
    exact Set.mem_iUnion.2 ⟨i, hx⟩
  · refine IsCompact.isClosed (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 (hP i)]; exact hc i
  · exact (hg i).comp continuous_subtype_val.continuousOn (fun x hx => hx)

theorem continuousOn_apply_of_mem_chart (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : NormalizedBlowupModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {W : Desingularization.LogRegularModels.Model k K} {A : Subalgebra k K} {f : K} (hM : F.IsNormalizedBlowupModel W) (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAW : Desingularization.LogRegularModels.spec A ⊆ W)
    (hf : f ∈ A) : @ContinuousOn _ _ F.normTopology _ (fun w : Desingularization.LogRegularModels.SeminormPoint k K => w.v f) (F.link ∩ F.tube (Desingularization.LogRegularModels.spec A)) := by
  obtain ⟨S, hS, hc, hr⟩ := exists_compact_normalizedSeminorms_range_eq_tube hv hi hp hm hM hA hAW
  haveI : CompactSpace (normalizedSeminorms A S) := isCompact_iff_compactSpace.1 hS
  refine continuousOn_range_of_continuous_comp hv hi hm hs hc hr Set.inter_subset_left ?_
  have e : ((fun w : Desingularization.LogRegularModels.SeminormPoint k K => w.v f) ∘ fun v : normalizedSeminorms A S => toPoint v.2.1) = fun v => evalOrZero v.1 f :=
    funext fun v => toPoint_v_eq_evalOrZero v.2.1 hf
  rw [e]; exact (continuous_evalOrZero f).comp continuous_subtype_val

end Desingularization.SemistableReduction.BirationalAlgebra.TubeTopology
