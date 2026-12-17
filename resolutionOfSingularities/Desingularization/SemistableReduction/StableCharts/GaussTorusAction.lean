import Desingularization.SemistableReduction.StableCharts.TorusFamilies
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.ChartDescentAndHenselRoots
import Desingularization.SemistableReduction.StableCharts.StabilityInHenselization
import Desingularization.SemistableReduction.StableCharts.HenselizationMap
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppend
import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace GaussTorusAction
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem henselizationIsImmediateIdempotent_normValuation : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω) := ImmediateExtensions.HenselizationClosureDistance.henselizationIsImmediateIdempotent (normValuation Ω)

theorem norm_symm_apply_eq_of_norm_apply_eq {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) (z : Ω) : ‖g.symm z‖ = ‖z‖ := by
  have h := hg (g.symm z)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem symm_apply_eq_self_of_apply_eq_self {g : Ω ≃ₐ[k] Ω} {x : Ω} (h : g x = x) : g.symm x = x :=
  (AlgEquiv.symm_apply_eq g).2 h.symm

theorem mem_henselization_of_mem {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) : x ∈ Desingularization.henselization (normValuation Ω) F :=
  ((henselizationIsImmediateIdempotent_normValuation (k := k) (Ω := Ω)) F).2.1 hx

theorem image_henselization_adjoinTuple_eq {F : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {g : Ω ≃ₐ[k] Ω}
    (hg : ∀ z, ‖g z‖ = ‖z‖) (ha : ∀ i, g (a i) = a i)
    (hF : ∀ f ∈ F, g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple F a) ∧ g.symm f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple F a)) :
    g '' Desingularization.henselization (normValuation Ω) (adjoinTuple F a) = Desingularization.henselization (normValuation Ω) (adjoinTuple F a) := by
  have hH := henselizationIsImmediateIdempotent_normValuation (k := k) (Ω := Ω)
  have h1 : ∀ x ∈ adjoinTuple F a, g x ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple F a) :=
    DominatingCharts.map_mem_henselization_of_adjoinTuple hH g F (adjoinTuple F a) a (fun f hf => (hF f hf).1)
      (fun i => by rw [ha i]; exact mem_henselization_of_mem (ChartCast.mem_adjoinTuple F a i))
  have h2 : ∀ x ∈ adjoinTuple F a, g.symm x ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple F a) :=
    DominatingCharts.map_mem_henselization_of_adjoinTuple hH g.symm F (adjoinTuple F a) a (fun f hf => (hF f hf).2)
      (fun i => by rw [symm_apply_eq_self_of_apply_eq_self (ha i)]; exact mem_henselization_of_mem (ChartCast.mem_adjoinTuple F a i))
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact DominatingCharts.map_mem_henselization_of_map_mem hH g hg _ _ h1 hz
  · intro z hz
    exact ⟨g.symm z, DominatingCharts.map_mem_henselization_of_map_mem hH g.symm (norm_symm_apply_eq_of_norm_apply_eq hg) _ _ h2 hz, by simp⟩

def familyOfIsometry (F : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (ha : ∀ i, g (a i) = a i)
    (hF : ∀ f ∈ F, g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple F a) ∧ g.symm f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple F a)) : IsometricFamily F a :=
  ⟨g, hg, ha, image_henselization_adjoinTuple_eq hg ha hF⟩

@[simp] theorem familyOfIsometry_toAlgEquiv (F : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) (hg) (ha) (hF) :
    (familyOfIsometry F a g hg ha hF).g = g := rfl

end GaussTorusAction
end Desingularization.SemistableReduction.FormalFlows
