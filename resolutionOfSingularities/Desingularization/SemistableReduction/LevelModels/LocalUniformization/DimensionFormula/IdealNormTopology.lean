import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CompactSeminormRanges
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

abbrev TopologyIndex {j} (F : EquivariantVarietyWithBoundary vk K j) := {J : IdealSheaf vk K // IsCoherentIdealSheaf F.X J ∧ IsCosupportedIn F.X J F.π}

noncomputable def idealNorms {j} (F : EquivariantVarietyWithBoundary vk K j) (w : SeminormPoint vk K) : TopologyIndex F → ℝ := fun J => idealNorm F.X J.1 w

theorem continuous_idealNorms {j} (F : EquivariantVarietyWithBoundary vk K j) : @Continuous _ _ F.normTopology _ (idealNorms F) := by
  letI := F.normTopology
  refine continuous_pi fun J => ?_
  exact continuous_iInf_dom (i := J) continuous_induced_dom

theorem isOpenSubspace_self (hv : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem eq_of_idealNorms_eq (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hm : ModelProperties vk) (hs : TubePointsSeparated vk) {j} {F : EquivariantVarietyWithBoundary vk K j}
    {w w' : SeminormPoint vk K} (hw : w ∈ F.normalizedTube) (hw' : w' ∈ F.normalizedTube) (h : idealNorms F w = idealNorms F w') : w = w' := by
  refine hs (hm.self F).1 (isOpenSubspace_self hv F.var) hw.1 hw'.1 ?_ ?_
  · rw [hw.2]
    exact (Real.exp_lt_exp.2 (by norm_num : (-1:ℝ) < 0)).trans_eq Real.exp_zero
  · intro J hJ hc
    have hc' : IsCosupportedIn F.X J F.π := fun R hR => by
      have := hc R hR
      rwa [hi.pull_self F.var F.idl hR] at this
    exact congrFun h ⟨J, hJ, hc'⟩

theorem hausdorff_of_subset_normalizedTube (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hm : ModelProperties vk) (hs : TubePointsSeparated vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {S : Set (SeminormPoint vk K)}
    (hS : S ⊆ F.normalizedTube) : @T2Space S (@instTopologicalSpaceSubtype _ _ F.normTopology) := by
  letI := F.normTopology
  exact T2Space.of_injective_continuous (f := fun x : S => idealNorms F x.1)
    (fun x y h => Subtype.ext (eq_of_idealNorms_eq hv hi hm hs (hS x.2) (hS y.2) h)) ((continuous_idealNorms F).comp continuous_subtype_val)

theorem continuousOn_of_continuous_comp_compact (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hm : ModelProperties vk) (hs : TubePointsSeparated vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] {Φ : M → SeminormPoint vk K} (hΦ : @Continuous _ _ _ F.normTopology Φ) {P : Set (SeminormPoint vk K)}
    (hP : Set.range Φ = P) (hPL : P ⊆ F.normalizedTube) {g : SeminormPoint vk K → ℝ} (hg : Continuous (g ∘ Φ)) :
    @ContinuousOn _ _ F.normTopology _ g P := by
  letI := F.normTopology
  haveI := hausdorff_of_subset_normalizedTube hv hi hm hs hPL
  let Ψ : M → P := fun m => ⟨Φ m, hP ▸ Set.mem_range_self m⟩
  have hc : Continuous Ψ := hΦ.subtype_mk _
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨x, hx⟩
    rw [← hP] at hx
    obtain ⟨m, rfl⟩ := hx
    exact ⟨m, rfl⟩
  have hq := hc.isClosedMap.isQuotientMap hc hsurj
  rw [continuousOn_iff_continuous_domRestrict]
  exact hq.continuous_iff.2 hg

theorem continuousOn_of_finite_compact_cover (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hm : ModelProperties vk) (hs : TubePointsSeparated vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {S : Set (SeminormPoint vk K)}
    (hSL : S ⊆ F.normalizedTube) {ι : Type*} [Finite ι] (P : ι → Set (SeminormPoint vk K)) (hP : ∀ i, P i ⊆ S) (hcov : S ⊆ ⋃ i, P i)
    (hc : ∀ i, @IsCompact _ F.normTopology (P i)) {g : SeminormPoint vk K → ℝ} (hg : ∀ i, @ContinuousOn _ _ F.normTopology _ g (P i)) :
    @ContinuousOn _ _ F.normTopology _ g S := by
  letI := F.normTopology
  haveI := hausdorff_of_subset_normalizedTube hv hi hm hs hSL
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite (fun i => ((↑) : S → SeminormPoint vk K) ⁻¹' P i)).continuous ?_ (fun i => ?_)
    (fun i => ?_)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (hcov x.2)
    exact Set.mem_iUnion.2 ⟨i, hx⟩
  · refine IsCompact.isClosed (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 (hP i)]
    exact hc i
  · exact (hg i).comp continuous_subtype_val.continuousOn (fun x hx => hx)

theorem continuousOn_eval_of_mem_chart (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hm : ModelProperties vk) (hs : TubePointsSeparated vk) {j} {F : EquivariantVarietyWithBoundary vk K j}
    {W : ModelSpace vk K} {A : Subalgebra vk.integer K} {f : K} (hM : F.IsAdmissibleBlowup W) (hA : IsAffineChart A) (hAW : spec A ⊆ W)
    (hf : f ∈ A) : @ContinuousOn _ _ F.normTopology _ (fun w : SeminormPoint vk K => w.v f) (F.normalizedTube ∩ F.tube (spec A)) := by
  obtain ⟨S, hS, hc, hr⟩ := exists_isCompact_normalizedSeminorms_range_eq hv hi hp hm hM hA hAW
  haveI : CompactSpace (normalizedSeminorms A S) := isCompact_iff_compactSpace.1 hS
  refine continuousOn_of_continuous_comp_compact hv hi hm hs hc hr Set.inter_subset_left ?_
  have e : ((fun w : SeminormPoint vk K => w.v f) ∘ fun v : normalizedSeminorms A S => toPoint v.2.1) = fun v => evalOrZero v.1 f :=
    funext fun v => toPoint_toFun_eq_evalOrZero v.2.1 hf
  rw [e]
  exact (continuous_evalOrZero f).comp continuous_subtype_val

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology
