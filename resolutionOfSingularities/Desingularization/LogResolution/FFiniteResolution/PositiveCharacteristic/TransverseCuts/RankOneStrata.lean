import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StratumGenericPoints
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero {K : Type u} [Field K] [Algebra k K] (hS : RegularParameterProperties k) {ξ : Subalgebra k K} {πξ : Set K}
    (C : LogCoordinates ξ πξ) (hE : IsEssentiallyFiniteType ξ) (hsnc : IsSimpleNormalCrossings C) (hc : C.c = 0) :
    nonUnitsIn ξ = spanIn ξ (Set.range (fun i => (C.e i : K))) := by
  rw [(hS.mem C hE hsnc).2.2.2.1]
  congr 1
  have : Set.range C.y = ∅ := by
    rw [Set.range_eq_empty_iff]; rw [hc]; exact Fin.isEmpty'
  rw [this, Set.union_empty]

theorem boundaryIdeal_subset_nonUnitsIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {ξ : Subalgebra k A.K}
    (hξX : ξ ∈ A.space) (C : LogCoordinates ξ (A.F.π ξ)) (hsnc : IsSimpleNormalCrossings C) (j : Fin C.r) : A.F.π ξ ⊆ nonUnitsIn ξ := by
  have hE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  refine (prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX (hB.self hl) C hsnc hl le_rfl).1 ?_
  classical
  exact prod_mem_nonUnitsIn _ (fun i => baseUnits_mem hS C hE hsnc i) j ((hS.mem C hE hsnc).1 j)

theorem isDiscreteValuationRing_of_isStratumGenericPoint_one (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hS : RegularParameterProperties k) (hK : KrullProperty k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    {ζ : Subalgebra k A.K} (h : IsStratumGenericPoint A φ ζ 1) : IsDiscreteValuationRing ζ := by
  obtain ⟨hζX, -, C, hsnc, hc, hr⟩ := h
  have hE := isEssentiallyFiniteType_of_mem_space hV A hζX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  obtain ⟨O, hO, hζO, -⟩ := hV.pt A.F.var hζX
  have i0 : Fin C.r := ⟨0, by omega⟩
  have he := (hS.mem C hE hsnc).1 i0
  have hne : (C.e i0 : A.K) ≠ 0 := Units.ne_zero _
  refine (hK.minimal ⟨O, hO, hζO⟩ he.1 hne (hB.self hl) he.2).2 fun ξ' hξ' hn => ?_
  have hle : ζ ≤ ξ' := (hB.spec_iff.1 hξ').2.1
  have hl' : IsLocalSubalgebra ξ' := (hB.spec_iff.1 hξ').1
  refine eq_of_mem_spec_of_dominates hB hl hξ' ⟨hle, ?_⟩
  rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C hE hsnc hc]
  refine (spanIn_subset_nonUnitsIn_iff hB hl' hle).2 ?_
  rintro _ ⟨i, rfl⟩
  have : i = i0 := Fin.ext (by omega)
  subst this
  exact ⟨hle he.1, hn⟩

theorem finite_isStratumGenericPoint_one (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (hK : KrullProperty k) (A : LocalizedFrame k)
    (φ : IdealSheaf k A.K) : {ζ | IsStratumGenericPoint A φ ζ 1}.Finite := by
  obtain ⟨⟨s, hs, -, hsc, hXs⟩, -⟩ := A.F.var
  have hf : ∀ O, ∃ f : A.K, O ∈ s → f ∈ O ∧ f ≠ 0 ∧ ∀ R ∈ spec O, f ∈ A.F.π R := by
    intro O
    by_cases hO : O ∈ s
    · have hOX : spec O ⊆ A.space := by show spec O ⊆ A.F.X; rw [hXs]; exact Set.subset_biUnion_of_mem hO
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
  refine Set.mem_biUnion hO ⟨hζO, isDiscreteValuationRing_of_isStratumGenericPoint_one hB hV hS hK A hζ, fun hu => ?_⟩
  exact (boundaryIdeal_subset_nonUnitsIn hB hV hI hS A hζX C hsnc ⟨0, by omega⟩ ((hf O hO).2.2 ζ hζO)).2 hu
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
