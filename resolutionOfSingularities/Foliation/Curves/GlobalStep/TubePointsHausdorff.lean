import Foliation.Curves.GlobalStep.TubePointsChartParametrization

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep
universe u
set_option linter.style.haveILetI false
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

abbrev CosupportedIdealIndex {j} (F : GradedVarietyWithBoundary k K j) := {J : IdealSheaf k K // IsCoherentIdeal F.space J ∧ IsCosupportedIn F.space J F.π}

noncomputable def cosupportedIdealNorms {j} (F : GradedVarietyWithBoundary k K j) (w : SeminormPoint k K) : CosupportedIdealIndex F → ℝ := fun J => idealNorm F.space J.1 w

theorem continuous_cosupportedIdealNorms {j} (F : GradedVarietyWithBoundary k K j) : @Continuous _ _ F.normTopology _ (cosupportedIdealNorms F) := by
  letI := F.normTopology
  refine continuous_pi fun J => ?_
  exact continuous_iInf_dom (i := J) continuous_induced_dom

theorem isOpenIn_self_of_isVariety (hv : NormalVarietyProperties k) {W : Model k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem eq_of_cosupportedIdealNorms_eq (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : ModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : GradedVarietyWithBoundary k K j}
    {w w' : SeminormPoint k K} (hw : w ∈ F.normalizedTubePoints) (hw' : w' ∈ F.normalizedTubePoints) (h : cosupportedIdealNorms F w = cosupportedIdealNorms F w') : w = w' := by
  refine hs (hm.isModel_self F).1 (isOpenIn_self_of_isVariety hv F.isVariety) hw.1 hw'.1 ?_ ?_
  · rw [hw.2]; exact (Real.exp_lt_exp.2 (by norm_num : (-1:ℝ) < 0)).trans_eq Real.exp_zero
  · intro J hJ hc
    have hc' : IsCosupportedIn F.space J F.π := fun R hR => by
      have := hc R hR; rwa [hi.pull_self F.isVariety F.isCoherentIdeal_boundaryIdeal hR] at this
    exact congrFun h ⟨J, hJ, hc'⟩

theorem t2Space_of_subset_normalizedTubePoints (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : ModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : GradedVarietyWithBoundary k K j} {S : Set (SeminormPoint k K)}
    (hS : S ⊆ F.normalizedTubePoints) : @T2Space S (@instTopologicalSpaceSubtype _ _ F.normTopology) := by
  letI := F.normTopology
  exact T2Space.of_injective_continuous (f := fun x : S => cosupportedIdealNorms F x.1)
    (fun x y h => Subtype.ext (eq_of_cosupportedIdealNorms_eq hv hi hm hs (hS x.2) (hS y.2) h)) ((continuous_cosupportedIdealNorms F).comp continuous_subtype_val)

theorem continuousOn_range_of_continuous_comp_of_compactSpace (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : ModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : GradedVarietyWithBoundary k K j} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] {Φ : M → SeminormPoint k K} (hΦ : @Continuous _ _ _ F.normTopology Φ) {P : Set (SeminormPoint k K)}
    (hP : Set.range Φ = P) (hPL : P ⊆ F.normalizedTubePoints) {g : SeminormPoint k K → ℝ} (hg : Continuous (g ∘ Φ)) :
    @ContinuousOn _ _ F.normTopology _ g P := by
  letI := F.normTopology
  haveI := t2Space_of_subset_normalizedTubePoints hv hi hm hs hPL
  let Ψ : M → P := fun m => ⟨Φ m, hP ▸ Set.mem_range_self m⟩
  have hc : Continuous Ψ := hΦ.subtype_mk _
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨x, hx⟩; rw [← hP] at hx; obtain ⟨m, rfl⟩ := hx; exact ⟨m, rfl⟩
  have hq := hc.isClosedMap.isQuotientMap hc hsurj
  rw [continuousOn_iff_continuous_domRestrict]
  exact hq.continuous_iff.2 hg

theorem continuousOn_of_finite_compact_cover (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hm : ModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : GradedVarietyWithBoundary k K j} {S : Set (SeminormPoint k K)}
    (hSL : S ⊆ F.normalizedTubePoints) {ι : Type*} [Finite ι] (P : ι → Set (SeminormPoint k K)) (hP : ∀ i, P i ⊆ S) (hcov : S ⊆ ⋃ i, P i)
    (hc : ∀ i, @IsCompact _ F.normTopology (P i)) {g : SeminormPoint k K → ℝ} (hg : ∀ i, @ContinuousOn _ _ F.normTopology _ g (P i)) :
    @ContinuousOn _ _ F.normTopology _ g S := by
  letI := F.normTopology
  haveI := t2Space_of_subset_normalizedTubePoints hv hi hm hs hSL
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite (fun i => ((↑) : S → SeminormPoint k K) ⁻¹' P i)).continuous ?_ (fun i => ?_)
    (fun i => ?_)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (hcov x.2)
    exact Set.mem_iUnion.2 ⟨i, hx⟩
  · refine IsCompact.isClosed (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 (hP i)]; exact hc i
  · exact (hg i).comp continuous_subtype_val.continuousOn (fun x hx => hx)

theorem continuousOn_valuation_apply_of_mem_chart (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : ModelProperties k) (hs : TubePointsSeparatedByIdealNorms k) {j} {F : GradedVarietyWithBoundary k K j}
    {W : Model k K} {A : Subalgebra k K} {f : K} (hM : F.IsModel W) (hA : IsAffineChart A) (hAW : spec A ⊆ W)
    (hf : f ∈ A) : @ContinuousOn _ _ F.normTopology _ (fun w : SeminormPoint k K => w.v f) (F.normalizedTubePoints ∩ F.tube (spec A)) := by
  obtain ⟨S, hS, hc, hr⟩ := exists_compact_seminorms_range_eq_tube_of_chart hv hi hp hm hM hA hAW
  haveI : CompactSpace (normalizedMulSeminorms A S) := isCompact_iff_compactSpace.1 hS
  refine continuousOn_range_of_continuous_comp_of_compactSpace hv hi hm hs hc hr Set.inter_subset_left ?_
  have e : ((fun w : SeminormPoint k K => w.v f) ∘ fun v : normalizedMulSeminorms A S => ptOfMulSeminorm v.2.1) = fun v => evalOrZero v.1 f :=
    funext fun v => ptOfMulSeminorm_v_eq_evalOrZero v.2.1 hf
  rw [e]; exact (continuous_evalOrZero f).comp continuous_subtype_val

end Foliation.Curves.GlobalStep
