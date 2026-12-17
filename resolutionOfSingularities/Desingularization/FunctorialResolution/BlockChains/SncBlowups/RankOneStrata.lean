import Desingularization.SemistableReduction.SncBlowups.RankOneStrata
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StratumGenericPoints
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.boundaryIdeal_subset_nonUnits (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ξ : Subalgebra k A.K}
    (hξX : ξ ∈ A.space) (C : Desingularization.LogRegularModels.LogCoordinates ξ (A.F.π ξ)) (hsnc : IsSncLogCoord C) (j : Fin C.r) : A.F.π ξ ⊆ Desingularization.LogRegularModels.nonUnits ξ := by
  have hE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hξX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  refine (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hξX (hB.self hl) C hsnc hl le_rfl).1 ?_
  classical
  exact prod_mem_nonUnits _ (fun i => monomialBase_mem hS C hE hsnc i) j ((hS.mem C hE hsnc).1 j)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isDiscreteValuationRing_of_isGenericPointOfStratum_one (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hS : SncLogCoordProperties k) (hK : KrullProperty k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {ζ : Subalgebra k A.K} (h : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1) : IsDiscreteValuationRing ζ := by
  obtain ⟨hζX, -, C, hsnc, hc, hr⟩ := h
  have hE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hζX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  obtain ⟨O, hO, hζO, -⟩ := hV.pt A.F.var hζX
  have i0 : Fin C.r := ⟨0, by omega⟩
  have he := (hS.mem C hE hsnc).1 i0
  have hne : (C.e i0 : A.K) ≠ 0 := Units.ne_zero _
  refine (hK.minimal ⟨O, hO, hζO⟩ he.1 hne (hB.self hl) he.2).2 fun ξ' hξ' hn => ?_
  have hle : ζ ≤ ξ' := (hB.spec_iff.1 hξ').2.1
  have hl' : IsLocalSubalgebra ξ' := (hB.spec_iff.1 hξ').1
  refine eq_of_mem_spec_of_dominates hB hl hξ' ⟨hle, ?_⟩
  rw [nonUnits_eq_spanIn_of_numFreeParams_eq_zero hS C hE hsnc hc]
  refine (spanIn_subset_nonUnits_iff hB hl' hle).2 ?_
  rintro _ ⟨i, rfl⟩
  have : i = i0 := Fin.ext (by omega)
  subst this
  exact ⟨hle he.1, hn⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.finite_setOf_isGenericPointOfStratum_one (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hK : KrullProperty k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) : {ζ | _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1}.Finite := by
  obtain ⟨⟨s, hs, -, hsc, hXs⟩, -⟩ := A.F.var
  have hf : ∀ O, ∃ f : A.K, O ∈ s → f ∈ O ∧ f ≠ 0 ∧ ∀ R ∈ Desingularization.LogRegularModels.spec O, f ∈ A.F.π R := by
    intro O
    by_cases hO : O ∈ s
    · have hOX : Desingularization.LogRegularModels.spec O ⊆ A.space := by show Desingularization.LogRegularModels.spec O ⊆ A.F.X; rw [hXs]; exact Set.subset_biUnion_of_mem hO
      obtain ⟨S, -, hSO, ⟨f, hfS, hf0⟩, hgen⟩ := A.F.idl O (hsc O hO) hOX
      exact ⟨f, fun _ => ⟨hSO hfS, hf0, fun R hR => by rw [hgen R hR]; exact mem_spanIn_of_mem hfS⟩⟩
    · exact ⟨0, fun h => absurd h hO⟩
  choose f hf using hf
  refine Set.Finite.subset (Set.Finite.biUnion hs fun O hO =>
    hK.fin (hB.chart (hsc O hO)).1 (hf O hO).1 (hf O hO).2.1) ?_
  intro ζ hζ
  have hζ' := hζ
  obtain ⟨hζX, -, C, hsnc, hc, hr⟩ := hζ'
  have hζX' : ζ ∈ A.F.X := hζX
  rw [hXs] at hζX'
  obtain ⟨O, hO, hζO⟩ := Set.mem_iUnion₂.1 hζX'
  refine Set.mem_biUnion hO ⟨hζO, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isDiscreteValuationRing_of_isGenericPointOfStratum_one hB hV hS hK A hζ, fun hu => ?_⟩
  exact (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.boundaryIdeal_subset_nonUnits hB hV hI hS A hζX C hsnc ⟨0, by omega⟩ ((hf O hO).2.2 ζ hζO)).2 hu
end
end Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
