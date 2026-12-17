import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.StrictNormalCrossingsFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtOfNormalCrossingsAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsAtOfFamilyAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsOverMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.SpecIdealSheaf
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.IrreducibleComponentList

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MaximalIrreducibleSubsets

theorem exists_subset_of_isIrreducible_subset_iUnion_closeds {X : Type u} [TopologicalSpace X] {q : ℕ} (V : Fin q → TopologicalSpace.Closeds X)
    (C : Set X) (hC : IsIrreducible C) (hCV : C ⊆ ⋃ j, (V j : Set X)) : ∃ j, C ⊆ (V j : Set X) := by
  classical
  let t : Finset (Set X) := Finset.univ.image (fun j => (V j : Set X))
  have hU : C ⊆ ⋃₀ (t : Set (Set X)) := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hCV hx)
    exact Set.mem_sUnion.mpr ⟨V j, by simp [t], hj⟩
  have hcl : ∀ z ∈ t, IsClosed z := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact (V j).2
  obtain ⟨z, hz, hCz⟩ := isIrreducible_iff_sUnion_isClosed.mp hC t hcl hU
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨j, hCz⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.IrreducibleComponentList

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MaximalIrreducibleSubsets Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.IrreducibleComponentList

theorem existsIrreducibleComponentList : ExistsIrreducibleComponentList.{u} := by
  intro X _ B
  have hTfin : {C : Set X | IsMaximalIrreducibleSubset (B : Set X) C}.Finite := finite_setOf_isMaximalIrreducibleSubset B
  let eT := hTfin.toFinset.equivFin
  let m := hTfin.toFinset.card
  have hCsT : ∀ i : Fin m, IsMaximalIrreducibleSubset (B : Set X) (eT.symm i).1 :=
    fun i => hTfin.mem_toFinset.mp (eT.symm i).2
  let Cs : Fin m → TopologicalSpace.Closeds X :=
    fun i => ⟨(eT.symm i).1, isClosed_of_isMaximalIrreducibleSubset B.2 (hCsT i)⟩
  have hCsirr : ∀ i, IsIrreducible (Cs i : Set X) := fun i => (hCsT i).prop.1
  have hCsB : ∀ i, (Cs i : Set X) ⊆ B := fun i => (hCsT i).prop.2
  refine ⟨m, Cs, hCsirr, ?_, ?_⟩
  · apply le_antisymm
    · exact Set.iUnion_subset hCsB
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := exists_isMaximalIrreducibleSubset_mem B x hx
      have hmem : C ∈ hTfin.toFinset := hTfin.mem_toFinset.mpr hC
      refine Set.mem_iUnion.mpr ⟨eT ⟨C, hmem⟩, ?_⟩
      show x ∈ ((eT.symm (eT ⟨C, hmem⟩)) : Set X)
      rw [Equiv.symm_apply_apply]
      exact hxC
  · intro i j hij
    have heq : (Cs i : Set X) = Cs j := le_antisymm hij ((hCsT i).2 ⟨hCsirr j, hCsB j⟩ hij)
    exact eT.symm.injective (Subtype.ext heq)

theorem strictNormalCrossingsFamilyIffOfIrreducibleComponents : StrictNormalCrossingsFamilyIffOfIrreducibleComponents.{u} := by
  intro X _ B q V hV x
  obtain ⟨hirr, hun, hnn⟩ := hV
  constructor
  · intro h
    exact normalCrossingsAtOfFamilyAt X B V x h ⟨⊤, trivial, by rw [hun]⟩
  · intro h
    refine normalCrossingsFamilyAtOfNormalCrossingsAt X B V hirr hnn
      (fun i => hun ▸ Set.subset_iUnion (fun j => (V j : Set X)) i) x h ?_
    intro C hC _
    obtain ⟨j, hj⟩ := exists_subset_of_isIrreducible_subset_iUnion_closeds V C hC.prop.1 (hun ▸ hC.prop.2)
    have hVB : (V j : Set X) ⊆ B := hun ▸ Set.subset_iUnion (fun j => (V j : Set X)) j
    exact ⟨j, le_antisymm (hC.2 ⟨hirr j, hVB⟩ hj) hj⟩

theorem localStrictNormalCrossingsResolutionOfLocalLogResolution : LocalStrictNormalCrossingsResolutionOfLocalLogResolution.{u} := by
  intro A _ _ _ hL S b I hb hred B hsing hint hfib hE hoff
  have : IsNoetherian S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hb
  obtain ⟨q, V, hV⟩ := existsIrreducibleComponentList S B
  obtain ⟨J, W, π, hJ, hπ, r, V', hV', hw⟩ := hL S b I hb hred B hsing hint hfib hE q V hV
    (fun x hx => (strictNormalCrossingsFamilyIffOfIrreducibleComponents S B q V hV x).mpr (hoff x hx))
  have : IsNoetherian W := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hπ
  exact ⟨J, W, π, hJ, hπ, fun w => (strictNormalCrossingsFamilyIffOfIrreducibleComponents W (preimageCloseds π B) r V' hV' w).mp (hw w)⟩

theorem localLogResolutionOfLocalStrictNormalCrossingsResolution : LocalLogResolutionOfLocalStrictNormalCrossingsResolution.{u} := by
  intro A _ _ _ hS S b I hb hred B hsing hint hfib hE q V hV hoff
  have : IsNoetherian S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hb
  obtain ⟨J, W, π, hJ, hπ, hw⟩ := hS S b I hb hred B hsing hint hfib hE
    (fun x hx => (strictNormalCrossingsFamilyIffOfIrreducibleComponents S B q V hV x).mp (hoff x hx))
  have : IsNoetherian W := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hπ
  obtain ⟨r, V', hV'⟩ := existsIrreducibleComponentList W (preimageCloseds π B)
  exact ⟨J, W, π, hJ, hπ, r, V', hV', fun w => (strictNormalCrossingsFamilyIffOfIrreducibleComponents W (preimageCloseds π B) r V' hV' w).mpr (hw w)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
