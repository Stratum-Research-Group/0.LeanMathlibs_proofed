import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominatedMapNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreimageInvariantOpen
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.mp h).2.1

theorem isLocalSubalgebra_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {z : Subalgebra vk.integer K}
    (hz : z ∈ W) : IsLocalSubalgebra z := by
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW hz
  exact (hB.pt ⟨A, hA, hzA⟩).1

theorem eq_of_dominates_map (hV : VarietyProperties vk) (i : K →ₐ[k] K') {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y) {z : Subalgebra vk.integer K'}
    (hz : IsLocalSubalgebra z) {y y₁ : Subalgebra vk.integer K} (hy : y ∈ Y) (hy₁ : y₁ ∈ Y) (hd : Dominates z (y.map (i.restrictScalars vk.integer)))
    (hd₁ : Dominates z (y₁.map (i.restrictScalars vk.integer))) : y₁ = y :=
  hV.dom_eq hY hy₁ hy (isLocalSubalgebra_comap i hz) (dominates_comap_of_dominates_map i hd₁) (dominates_comap_of_dominates_map i hd)

theorem pullbackIdeal_eq_span_image (hV : VarietyProperties vk) (i : K →ₐ[k] K') {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y) (I : IdealSheaf vk K)
    {z : Subalgebra vk.integer K'} (hz : IsLocalSubalgebra z) {y : Subalgebra vk.integer K} (hy : y ∈ Y) (hd : Dominates z (y.map (i.restrictScalars vk.integer))) :
    pullbackIdeal i Y I z = span z (i '' I y) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    rw [eq_of_dominates_map hV i hY hz hy hR hd hdR] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨y, hy, hd, f, hf, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreimageInvariantOpen
