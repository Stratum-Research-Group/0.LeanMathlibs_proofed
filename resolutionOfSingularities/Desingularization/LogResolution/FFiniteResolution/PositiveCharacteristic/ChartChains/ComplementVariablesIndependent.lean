import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace TubePoints

theorem complementVarsIndependent : GoodIdealOnSquareExists.ComplementVarsIndependent k := by
  intro A₀ Ac AU ι υ _ _ ic μ iU u N cp κ hc hU hκi hκμ
  classical
  have hrange : κ.fieldRange =
      IntermediateField.adjoin k ((iU.fieldRange : Set AU.K) ∪ u '' Set.range cp) := by
    rw [AlgHom.fieldRange_eq_map, ← hc.gen, IntermediateField.adjoin_map]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, hx | hx, rfl⟩
      · obtain ⟨f, rfl⟩ := hx
        refine IntermediateField.subset_adjoin k _ (Or.inl ?_)
        rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
        exact ⟨f, (hκi f).symm⟩
      · obtain ⟨b, rfl⟩ := hx
        exact IntermediateField.subset_adjoin k _ (Or.inr ⟨cp b, ⟨b, rfl⟩, (hκμ b).symm⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ (hx | ⟨a, ⟨b, rfl⟩, rfl⟩)
      · rw [SetLike.mem_coe, AlgHom.mem_fieldRange] at hx
        obtain ⟨f, rfl⟩ := hx
        exact IntermediateField.subset_adjoin k _ ⟨ic f, Or.inl ⟨f, rfl⟩, hκi f⟩
      · exact IntermediateField.subset_adjoin k _ ⟨μ b, Or.inr ⟨b, rfl⟩, hκμ b⟩
  have hind : AlgebraicIndependent (Algebra.adjoin iU.fieldRange (u '' Set.range cp))
      (fun a : ((Set.range cp)ᶜ : Set υ) => u a) :=
    hU.indep.adjoin_of_disjoint disjoint_compl_right
  have hind2 := IntermediateField.algebraicIndependent_adjoin_iff.mpr hind
  have hL : (IntermediateField.adjoin iU.fieldRange (u '' Set.range cp)).restrictScalars k
      = κ.fieldRange := by
    rw [hrange, IntermediateField.restrictScalars_adjoin]
  have hmem : ∀ x ∈ κ.fieldRange,
      x ∈ IntermediateField.adjoin iU.fieldRange (u '' Set.range cp) := by
    intro x hx
    rw [← hL] at hx
    exact hx
  let f : κ.fieldRange →+* IntermediateField.adjoin iU.fieldRange (u '' Set.range cp) :=
    { toFun := fun x => ⟨x.1, hmem x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨?_, ?_⟩
  · exact AlgebraicIndependent.of_ringHom_of_comp_eq f (RingHom.id AU.K) hind2
      (by intro x y h; have h' := congrArg Subtype.val h; exact Subtype.ext h')
      (RingHom.ext fun _ => rfl)
  · rw [eq_top_iff, ← hU.gen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin k _ (Or.inl ⟨ic f, hκi f⟩)
    · by_cases ha : a ∈ Set.range cp
      · obtain ⟨b, rfl⟩ := ha
        exact IntermediateField.subset_adjoin k _ (Or.inl ⟨μ b, hκμ b⟩)
      · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨a, ha⟩, rfl⟩)

end TubePoints

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
