import Desingularization.LogResolution.AdditivePolynomials.CombinationSubring
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

abbrev combinationClosure (K' : Subfield P) (L : Subring P) : Subring P := (combinationSubring K' L).topologicalClosure

def toCombinationClosure (K' : Subfield P) (L : Subring P) : combinationSubring K' L → combinationClosure K' L :=
  fun x => ⟨x.1, (combinationSubring K' L).le_topologicalClosure x.2⟩

lemma isUniformInducing_toCombinationClosure : IsUniformInducing (toCombinationClosure K' L) := by
  have h1 : IsUniformInducing (Subtype.val : combinationClosure K' L → P) := isUniformInducing_val _
  rw [← h1.of_comp_iff]
  exact isUniformInducing_val _

lemma denseRange_toCombinationClosure : DenseRange (toCombinationClosure K' L) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono (fun x (hx : x ∈ (combinationSubring K' L : Set P)) => ?_) y.2
  exact ⟨toCombinationClosure K' L ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

variable {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d)

noncomputable def combinationMap (L : Subring P) (d : K' →+* K') : combinationSubring K' L → P := fun x => mapCoeffsOnCombination L d x.1

include hd in
lemma uniformContinuous_combinationMap : UniformContinuous (combinationMap L d) := by
  refine Isometry.uniformContinuous (Isometry.of_dist_eq fun x y => ?_)
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, combinationMap, combinationMap, ← mapCoeffsOnCombination_sub hd x.2 y.2,
    norm_mapCoeffsOnCombination hd ((combinationSubring K' L).sub_mem x.2 y.2)]

variable [CompleteSpace P]

noncomputable def continuousExtension (L : Subring P) (d : K' →+* K') : combinationClosure K' L → P :=
  (isUniformInducing_toCombinationClosure.isDenseInducing denseRange_toCombinationClosure).extend (combinationMap L d)

include hd in
lemma continuousExtension_toCombinationClosure (x : combinationSubring K' L) : continuousExtension L d (toCombinationClosure K' L x) = mapCoeffsOnCombination L d x.1 :=
  uniformly_extend_of_ind isUniformInducing_toCombinationClosure denseRange_toCombinationClosure (uniformContinuous_combinationMap hd) x

include hd in
lemma continuous_continuousExtension : Continuous (continuousExtension L d) :=
  (uniformContinuous_uniformly_extend isUniformInducing_toCombinationClosure denseRange_toCombinationClosure (uniformContinuous_combinationMap hd)).continuous

include hd in
lemma continuousExtension_mem (y : combinationClosure K' L) : continuousExtension L d y ∈ combinationClosure K' L := by
  refine isClosed_property (p := fun y => continuousExtension L d y ∈ combinationClosure K' L) denseRange_toCombinationClosure ?_ (fun a => ?_) y
  · exact (Subring.isClosed_topologicalClosure _).preimage (continuous_continuousExtension hd)
  · rw [continuousExtension_toCombinationClosure hd]; exact (combinationSubring K' L).le_topologicalClosure (mapCoeffsOnCombination_mem hd a.2)

include hd in
lemma norm_continuousExtension (y : combinationClosure K' L) : ‖continuousExtension L d y‖ = ‖(y : P)‖ := by
  refine isClosed_property (p := fun y : combinationClosure K' L => ‖continuousExtension L d y‖ = ‖(y : P)‖) denseRange_toCombinationClosure ?_ (fun a => ?_) y
  · exact isClosed_eq (continuous_norm.comp (continuous_continuousExtension hd)) (continuous_norm.comp continuous_subtype_val)
  · rw [continuousExtension_toCombinationClosure hd]; exact norm_mapCoeffsOnCombination hd a.2

include hd in
lemma continuousExtension_add (y z : combinationClosure K' L) : continuousExtension L d (y + z) = continuousExtension L d y + continuousExtension L d z := by
  refine isClosed_property2 (p := fun y z : combinationClosure K' L => continuousExtension L d (y + z) = continuousExtension L d y + continuousExtension L d z)
    denseRange_toCombinationClosure ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_continuousExtension hd).comp continuous_add)
      (((continuous_continuousExtension hd).comp continuous_fst).add ((continuous_continuousExtension hd).comp continuous_snd))
  · have : toCombinationClosure K' L a + toCombinationClosure K' L b = toCombinationClosure K' L (a + b) := rfl
    rw [this, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd]; exact mapCoeffsOnCombination_add hd a.2 b.2

include hd in
lemma continuousExtension_mul (y z : combinationClosure K' L) : continuousExtension L d (y * z) = continuousExtension L d y * continuousExtension L d z := by
  refine isClosed_property2 (p := fun y z : combinationClosure K' L => continuousExtension L d (y * z) = continuousExtension L d y * continuousExtension L d z)
    denseRange_toCombinationClosure ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_continuousExtension hd).comp continuous_mul)
      (((continuous_continuousExtension hd).comp continuous_fst).mul ((continuous_continuousExtension hd).comp continuous_snd))
  · have : toCombinationClosure K' L a * toCombinationClosure K' L b = toCombinationClosure K' L (a * b) := rfl
    rw [this, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd]; exact mapCoeffsOnCombination_mul hd a.2 b.2

include hd in
lemma continuousExtension_one : continuousExtension L d 1 = 1 := by
  have : (1 : combinationClosure K' L) = toCombinationClosure K' L 1 := rfl
  rw [this, continuousExtension_toCombinationClosure hd]; exact mapCoeffsOnCombination_one hd

noncomputable def closureExtensionHom (hd : IsIsometricOnCombinations (L := L) d) : combinationClosure K' L →+* combinationClosure K' L where
  toFun y := ⟨continuousExtension L d y, continuousExtension_mem hd y⟩
  map_one' := Subtype.ext (continuousExtension_one hd)
  map_mul' y z := Subtype.ext (continuousExtension_mul hd y z)
  map_zero' := by
    have h := continuousExtension_add hd 0 0
    rw [add_zero] at h
    exact Subtype.ext (left_eq_add.1 h)
  map_add' y z := Subtype.ext (continuousExtension_add hd y z)

lemma closureExtensionHom_apply (y : combinationClosure K' L) : (closureExtensionHom hd y : P) = continuousExtension L d y := rfl

lemma continuous_closureExtensionHom : Continuous (closureExtensionHom hd) :=
  Continuous.subtype_mk (continuous_continuousExtension hd) _

lemma closureExtensionHom_toCombinationClosure (x : combinationSubring K' L) : (closureExtensionHom hd (toCombinationClosure K' L x) : P) = mapCoeffsOnCombination L d x.1 := continuousExtension_toCombinationClosure hd x

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
