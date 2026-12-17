import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DegreeHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

abbrev actionClosure (K' : Subfield P) (L : Subring P) : Subring P := (Combination K' L).topologicalClosure

def embedding (K' : Subfield P) (L : Subring P) : Combination K' L → actionClosure K' L :=
  fun x => ⟨x.1, (Combination K' L).le_topologicalClosure x.2⟩

lemma isUniformInducing_embedding : IsUniformInducing (embedding K' L) := by
  have h1 : IsUniformInducing (Subtype.val : actionClosure K' L → P) := isUniformInducing_val _
  rw [← h1.of_comp_iff]
  exact isUniformInducing_val _

lemma denseRange_embedding : DenseRange (embedding K' L) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono (fun x (hx : x ∈ (Combination K' L : Set P)) => ?_) y.2
  exact ⟨embedding K' L ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

variable {d : K' →+* K'} (hd : IsIsomorphic (L := L) d)

noncomputable def invariantComponent (L : Subring P) (d : K' →+* K') : Combination K' L → P := fun x => FundamentalDomain L d x.1

include hd in
lemma uniformContinuous_coeffMap : UniformContinuous (invariantComponent L d) := by
  refine Isometry.uniformContinuous (Isometry.of_dist_eq fun x y => ?_)
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, invariantComponent, invariantComponent, ← degreeHom_sub hd x.2 y.2,
    degreeHom_norm hd ((Combination K' L).sub_mem x.2 y.2)]

variable [CompleteSpace P]

noncomputable def twistMap (L : Subring P) (d : K' →+* K') : actionClosure K' L → P :=
  (isUniformInducing_embedding.isDenseInducing denseRange_embedding).extend (invariantComponent L d)

include hd in
lemma psi_comp_embedding (x : Combination K' L) : twistMap L d (embedding K' L x) = FundamentalDomain L d x.1 :=
  uniformly_extend_of_ind isUniformInducing_embedding denseRange_embedding (uniformContinuous_coeffMap hd) x

include hd in
lemma continuous_psi : Continuous (twistMap L d) :=
  (uniformContinuous_uniformly_extend isUniformInducing_embedding denseRange_embedding (uniformContinuous_coeffMap hd)).continuous

include hd in
lemma psi_mem (y : actionClosure K' L) : twistMap L d y ∈ actionClosure K' L := by
  refine isClosed_property (p := fun y => twistMap L d y ∈ actionClosure K' L) denseRange_embedding ?_ (fun a => ?_) y
  · exact (Subring.isClosed_topologicalClosure _).preimage (continuous_psi hd)
  · rw [psi_comp_embedding hd]; exact (Combination K' L).le_topologicalClosure (degreeHom_mem hd a.2)

include hd in
lemma norm_inverseMap (y : actionClosure K' L) : ‖twistMap L d y‖ = ‖(y : P)‖ := by
  refine isClosed_property (p := fun y : actionClosure K' L => ‖twistMap L d y‖ = ‖(y : P)‖) denseRange_embedding ?_
    (fun a => ?_) y
  · exact isClosed_eq (continuous_norm.comp (continuous_psi hd))
      (continuous_norm.comp continuous_subtype_val)
  · rw [psi_comp_embedding hd]; exact degreeHom_norm hd a.2

include hd in
lemma psi_add (y z : actionClosure K' L) : twistMap L d (y + z) = twistMap L d y + twistMap L d z := by
  refine isClosed_property2 (p := fun y z : actionClosure K' L => twistMap L d (y + z) = twistMap L d y + twistMap L d z)
    denseRange_embedding ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_psi hd).comp continuous_add)
      (((continuous_psi hd).comp continuous_fst).add ((continuous_psi hd).comp continuous_snd))
  · have : embedding K' L a + embedding K' L b = embedding K' L (a + b) := rfl
    rw [this, psi_comp_embedding hd, psi_comp_embedding hd, psi_comp_embedding hd]; exact degreeHom_add hd a.2 b.2

include hd in
lemma psi_mul (y z : actionClosure K' L) : twistMap L d (y * z) = twistMap L d y * twistMap L d z := by
  refine isClosed_property2 (p := fun y z : actionClosure K' L => twistMap L d (y * z) = twistMap L d y * twistMap L d z)
    denseRange_embedding ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_psi hd).comp continuous_mul)
      (((continuous_psi hd).comp continuous_fst).mul ((continuous_psi hd).comp continuous_snd))
  · have : embedding K' L a * embedding K' L b = embedding K' L (a * b) := rfl
    rw [this, psi_comp_embedding hd, psi_comp_embedding hd, psi_comp_embedding hd]; exact degreeHom_mul hd a.2 b.2

include hd in
lemma psi_one : twistMap L d 1 = 1 := by
  have : (1 : actionClosure K' L) = embedding K' L 1 := rfl
  rw [this, psi_comp_embedding hd]; exact degreeHom_one hd

noncomputable def extensionHom (hd : IsIsomorphic (L := L) d) : actionClosure K' L →+* actionClosure K' L where
  toFun y := ⟨twistMap L d y, psi_mem hd y⟩
  map_one' := Subtype.ext (psi_one hd)
  map_mul' y z := Subtype.ext (psi_mul hd y z)
  map_zero' := by
    have h := psi_add hd 0 0
    rw [add_zero] at h
    exact Subtype.ext (left_eq_add.1 h)
  map_add' y z := Subtype.ext (psi_add hd y z)

lemma extendedHom_coe (y : actionClosure K' L) : (extensionHom hd y : P) = twistMap L d y := rfl

lemma continuous_extendedHom : Continuous (extensionHom hd) :=
  Continuous.subtype_mk (continuous_psi hd) _

lemma extendedHom_comp_embedding (x : Combination K' L) : (extensionHom hd (embedding K' L x) : P) = FundamentalDomain L d x.1 := psi_comp_embedding hd x

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
