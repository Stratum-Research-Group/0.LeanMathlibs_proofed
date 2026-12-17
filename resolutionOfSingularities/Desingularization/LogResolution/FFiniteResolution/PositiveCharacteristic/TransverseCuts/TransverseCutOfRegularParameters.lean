import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.QuotientsOfMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
universe u

theorem transverseCutProperties_of_regularParameterProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hS : RegularParameterProperties k) : TransverseCutProperties k := by
  intro K K' _ _ _ _ π ξ R ρ r c hR hξ hρ hcut
  obtain ⟨C, b, hsnc, hr, hcl⟩ := hcut
  subst hr
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hcl' : closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' ↑(Finset.univ : Finset (Fin C.r)) ∪
      C.y '' ↑(Finset.univ.map b)) := by
    rw [hcl]; congr 2
    · rw [Finset.coe_univ, Set.image_univ]
    · ext w; simp
  have he := (hS.mem C hR hsnc).1
  let u : Fin C.r → ξ := fun i => ⟨C.e i, hRξ (he i).1⟩
  obtain ⟨htr, C', σ, hC', -, -, -⟩ := trdeg_eq_and_exists_logCoordinates_residueImage hS C hR hsnc hξ hρ Finset.univ (Finset.univ.map b) hcl'
    (by simp) {1} u (fun i => rfl) (by simp)
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin] at htr
  have hE := isEssentiallyFiniteType_residueImage hR hξ hρ
  refine ⟨htr, hE, hS.normal C' hE hC', ⟨C', hC'⟩, isUnitIn_div_monomials_of_mem_spec hS C hR hsnc hξ ?_, ?_⟩
  · intro i; rw [hcl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  · intro x y hgen; exact isMinimalGenerators_append_of_closureIdeal hS C hR hsnc hξ hρ b hcl x y hgen
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
