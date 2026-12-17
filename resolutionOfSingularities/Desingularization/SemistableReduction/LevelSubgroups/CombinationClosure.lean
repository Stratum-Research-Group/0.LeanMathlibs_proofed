import Desingularization.SemistableReduction.LevelSubgroups.CombinationSubring
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

abbrev combinationClosure (K' : Subfield P) (L : Subring P) : Subring P := (combinationSubring K' L).topologicalClosure

def combinationToClosure (K' : Subfield P) (L : Subring P) : combinationSubring K' L → combinationClosure K' L :=
  fun x => ⟨x.1, (combinationSubring K' L).le_topologicalClosure x.2⟩

lemma isUniformInducing_combinationToClosure : IsUniformInducing (combinationToClosure K' L) := by
  have h1 : IsUniformInducing (Subtype.val : combinationClosure K' L → P) := isUniformInducing_val _
  rw [← h1.of_comp_iff]
  exact isUniformInducing_val _

lemma denseRange_combinationToClosure : DenseRange (combinationToClosure K' L) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono (fun x (hx : x ∈ (combinationSubring K' L : Set P)) => ?_) y.2
  exact ⟨combinationToClosure K' L ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

variable {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d)

noncomputable def combinationMap (L : Subring P) (d : K' →+* K') : combinationSubring K' L → P := fun x => mapCoeffsOnCombination L d x.1

include hd in
lemma uniformContinuous_combinationMap : UniformContinuous (combinationMap L d) := by
  refine Isometry.uniformContinuous (Isometry.of_dist_eq fun x y => ?_)
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, combinationMap, combinationMap, ← mapCoeffsOnCombination_sub hd x.2 y.2,
    norm_mapCoeffsOnCombination hd ((combinationSubring K' L).sub_mem x.2 y.2)]

variable [CompleteSpace P]

noncomputable def closureExtend (L : Subring P) (d : K' →+* K') : combinationClosure K' L → P :=
  (isUniformInducing_combinationToClosure.isDenseInducing denseRange_combinationToClosure).extend (combinationMap L d)

include hd in
lemma closureExtend_combinationToClosure (x : combinationSubring K' L) : closureExtend L d (combinationToClosure K' L x) = mapCoeffsOnCombination L d x.1 :=
  uniformly_extend_of_ind isUniformInducing_combinationToClosure denseRange_combinationToClosure (uniformContinuous_combinationMap hd) x

include hd in
lemma continuous_closureExtend : Continuous (closureExtend L d) :=
  (uniformContinuous_uniformly_extend isUniformInducing_combinationToClosure denseRange_combinationToClosure (uniformContinuous_combinationMap hd)).continuous

include hd in
lemma closureExtend_mem (y : combinationClosure K' L) : closureExtend L d y ∈ combinationClosure K' L := by
  refine isClosed_property (p := fun y => closureExtend L d y ∈ combinationClosure K' L) denseRange_combinationToClosure ?_ (fun a => ?_) y
  · exact (Subring.isClosed_topologicalClosure _).preimage (continuous_closureExtend hd)
  · rw [closureExtend_combinationToClosure hd]; exact (combinationSubring K' L).le_topologicalClosure (mapCoeffsOnCombination_mem hd a.2)

include hd in
lemma norm_closureExtend (y : combinationClosure K' L) : ‖closureExtend L d y‖ = ‖(y : P)‖ := by
  refine isClosed_property (p := fun y : combinationClosure K' L => ‖closureExtend L d y‖ = ‖(y : P)‖) denseRange_combinationToClosure ?_ (fun a => ?_) y
  · exact isClosed_eq (continuous_norm.comp (continuous_closureExtend hd)) (continuous_norm.comp continuous_subtype_val)
  · rw [closureExtend_combinationToClosure hd]; exact norm_mapCoeffsOnCombination hd a.2

include hd in
lemma closureExtend_add (y z : combinationClosure K' L) : closureExtend L d (y + z) = closureExtend L d y + closureExtend L d z := by
  refine isClosed_property2 (p := fun y z : combinationClosure K' L => closureExtend L d (y + z) = closureExtend L d y + closureExtend L d z)
    denseRange_combinationToClosure ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_closureExtend hd).comp continuous_add)
      (((continuous_closureExtend hd).comp continuous_fst).add ((continuous_closureExtend hd).comp continuous_snd))
  · have : combinationToClosure K' L a + combinationToClosure K' L b = combinationToClosure K' L (a + b) := rfl
    rw [this, closureExtend_combinationToClosure hd, closureExtend_combinationToClosure hd, closureExtend_combinationToClosure hd]; exact mapCoeffsOnCombination_add hd a.2 b.2

include hd in
lemma closureExtend_mul (y z : combinationClosure K' L) : closureExtend L d (y * z) = closureExtend L d y * closureExtend L d z := by
  refine isClosed_property2 (p := fun y z : combinationClosure K' L => closureExtend L d (y * z) = closureExtend L d y * closureExtend L d z)
    denseRange_combinationToClosure ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_closureExtend hd).comp continuous_mul)
      (((continuous_closureExtend hd).comp continuous_fst).mul ((continuous_closureExtend hd).comp continuous_snd))
  · have : combinationToClosure K' L a * combinationToClosure K' L b = combinationToClosure K' L (a * b) := rfl
    rw [this, closureExtend_combinationToClosure hd, closureExtend_combinationToClosure hd, closureExtend_combinationToClosure hd]; exact mapCoeffsOnCombination_mul hd a.2 b.2

include hd in
lemma closureExtend_one : closureExtend L d 1 = 1 := by
  have : (1 : combinationClosure K' L) = combinationToClosure K' L 1 := rfl
  rw [this, closureExtend_combinationToClosure hd]; exact mapCoeffsOnCombination_one hd

noncomputable def closureExtendRingHom (hd : IsIsometricOnCombinations (L := L) d) : combinationClosure K' L →+* combinationClosure K' L where
  toFun y := ⟨closureExtend L d y, closureExtend_mem hd y⟩
  map_one' := Subtype.ext (closureExtend_one hd)
  map_mul' y z := Subtype.ext (closureExtend_mul hd y z)
  map_zero' := by
    have h := closureExtend_add hd 0 0
    rw [add_zero] at h
    exact Subtype.ext (left_eq_add.1 h)
  map_add' y z := Subtype.ext (closureExtend_add hd y z)

lemma closureExtendRingHom_coe (y : combinationClosure K' L) : (closureExtendRingHom hd y : P) = closureExtend L d y := rfl

lemma continuous_closureExtendRingHom : Continuous (closureExtendRingHom hd) :=
  Continuous.subtype_mk (continuous_closureExtend hd) _

lemma closureExtendRingHom_combinationToClosure (x : combinationSubring K' L) : (closureExtendRingHom hd (combinationToClosure K' L x) : P) = mapCoeffsOnCombination L d x.1 := closureExtend_combinationToClosure hd x

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
