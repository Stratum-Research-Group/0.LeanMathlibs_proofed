import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace GaussTorus
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem henselizationIsImmediateField_normValuation : HenselianValuations.HenselizationIsImmediateField k Ω (normValuation Ω) := HenselianValuations.HenselizationField.henselizationIsImmediateField (normValuation Ω)

theorem norm_symm_apply_of_isometry {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) (z : Ω) : ‖g.symm z‖ = ‖z‖ := by
  have h := hg (g.symm z)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem symm_apply_eq_self_of_apply_eq_self {g : Ω ≃ₐ[k] Ω} {x : Ω} (h : g x = x) : g.symm x = x :=
  (AlgEquiv.symm_apply_eq g).2 h.symm

theorem mem_henselization_of_mem {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) : x ∈ henselization (normValuation Ω) F :=
  ((henselizationIsImmediateField_normValuation (k := k) (Ω := Ω)) F).2.1 hx

theorem image_henselization_adjoinParams_eq {F : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {g : Ω ≃ₐ[k] Ω}
    (hg : ∀ z, ‖g z‖ = ‖z‖) (ha : ∀ i, g (a i) = a i)
    (hF : ∀ f ∈ F, g f ∈ henselization (normValuation Ω) (adjoinParams F a) ∧ g.symm f ∈ henselization (normValuation Ω) (adjoinParams F a)) :
    g '' henselization (normValuation Ω) (adjoinParams F a) = henselization (normValuation Ω) (adjoinParams F a) := by
  have hH := henselizationIsImmediateField_normValuation (k := k) (Ω := Ω)
  have h1 : ∀ x ∈ adjoinParams F a, g x ∈ henselization (normValuation Ω) (adjoinParams F a) :=
    EventuallyOnCharts.adjoinParams_map_mem_henselization hH g F (adjoinParams F a) a (fun f hf => (hF f hf).1)
      (fun i => by rw [ha i]; exact mem_henselization_of_mem (CastChart.apply_mem_adjoinParams F a i))
  have h2 : ∀ x ∈ adjoinParams F a, g.symm x ∈ henselization (normValuation Ω) (adjoinParams F a) :=
    EventuallyOnCharts.adjoinParams_map_mem_henselization hH g.symm F (adjoinParams F a) a (fun f hf => (hF f hf).2)
      (fun i => by rw [symm_apply_eq_self_of_apply_eq_self (ha i)]; exact mem_henselization_of_mem (CastChart.apply_mem_adjoinParams F a i))
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact EventuallyOnCharts.map_mem_henselization_of_mem_henselization hH g hg _ _ h1 hz
  · intro z hz
    exact ⟨g.symm z, EventuallyOnCharts.map_mem_henselization_of_mem_henselization hH g.symm (norm_symm_apply_of_isometry hg) _ _ h2 hz, by simp⟩

def familyOfIsometry (F : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (ha : ∀ i, g (a i) = a i)
    (hF : ∀ f ∈ F, g f ∈ henselization (normValuation Ω) (adjoinParams F a) ∧ g.symm f ∈ henselization (normValuation Ω) (adjoinParams F a)) : ParameterFamily F a :=
  ⟨g, hg, ha, image_henselization_adjoinParams_eq hg ha hF⟩

@[simp] theorem familyOfIsometry_aut (F : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) (hg) (ha) (hF) :
    (familyOfIsometry F a g hg ha hF).g = g := rfl

end GaussTorus
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
