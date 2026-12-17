import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StalkSpanImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma mul_mem_span_image_mul {R : Subalgebra vk.integer K} {S : Set K} (c : K) {y : K} (hy : y ∈ span R S) :
    c * y ∈ span R ((fun z => c * z) '' S) := by
  unfold span at hy ⊢
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : c * (r • y) = r • (c * y) := by rw [Subalgebra.smul_def, Subalgebra.smul_def]; ring
    rw [e]; exact Submodule.smul_mem _ _ hy

lemma span_subset_of_le {R'' O : Subalgebra vk.integer K} (h : R'' ≤ O) {G T : Set K} (hG : G ⊆ span O T) :
    span R'' G ⊆ span O T := fun _ hx => span_subset_of_subset_span hG (span_subset_span_of_le h hx)

end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma map_mem_pullbackIdeal (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} (i : A.K →ₐ[k] B.K) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J)
    {Rc Rx : Subalgebra vk.integer A.K} (hRc : Rc ∈ A.variety) (hRx : Rx ∈ A.variety) (hle : Rc ≤ Rx) {R'' : Subalgebra vk.integer B.K}
    (hd : Dominates R'' (Rx.map (i.restrictScalars vk.integer))) {f : A.K} (hf : f ∈ J Rc) : i f ∈ pullbackIdeal i A.variety J R'' := by
  have hfx : f ∈ J Rx := by rw [hI.gen A.F.var hJ hRc hRx hle]; exact mem_span_of_mem hf
  exact mem_span_of_mem ⟨Rx, hRx, hd, f, hfx, rfl⟩

lemma pullbackIdeal_subset_span_image (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} (i : A.K →ₐ[k] B.K) {J : IdealSheaf vk A.K}
    (hJ : IsCoherentIdealSheaf A.variety J) {Rc : Subalgebra vk.integer A.K} (hRc : Rc ∈ A.variety) {R'' O : Subalgebra vk.integer B.K}
    (hdO : Dominates O R'') (hOl : IsLocalSubalgebra (O.comap (i.restrictScalars vk.integer))) (hRcO : Rc ≤ O.comap (i.restrictScalars vk.integer)) :
    pullbackIdeal i A.variety J R'' ⊆ span O (i '' J Rc) := by
  apply span_subset_of_le hdO.1
  rintro _ ⟨R', hR', hdR', f, hf, rfl⟩
  have h1 : R' ≤ O.comap (i.restrictScalars vk.integer) := fun x hx => hdO.1 (hdR'.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
  exact map_mem_span_image_stalk hB hV hI i A.F.var hJ hRc hR' hOl hRcO h1 hf

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
