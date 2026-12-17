import Desingularization.WeakFactorization.ChamberCharts.WeightZeroBasis.UnitLattice
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts.WeightZeroBasis
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ch : ToricChart k K} {Inv : Finset (Fin Ch.dim)}
  {κ1 : Fin Ch.dim → ℤ}
variable (hκ0 : ∀ j ∈ freeIndices Ch Inv, κ1 j = 0) (hw : Ch.weight κ1 = 1)

theorem mem_of_mem_firstPart {j : Fin Ch.dim} (h : j ∈ boundaryIndices Ch Inv) : j ∈ freeIndices Ch Inv := by
  rw [mem_boundaryIndices] at h
  exact mem_freeIndices.2 ⟨lt_of_lt_of_le h.1 Ch.5, h.2⟩

theorem mem_of_mem_secondPart {j : Fin Ch.dim} (h : j ∈ interiorIndices Ch Inv) : j ∈ freeIndices Ch Inv := by
  rw [mem_interiorIndices] at h
  exact mem_freeIndices.2 h.2

theorem firstPart_secondPart_ne {i j : Fin Ch.dim} (hi : i ∈ boundaryIndices Ch Inv) (hj : j ∈ interiorIndices Ch Inv) : i ≠ j := by
  rintro rfl
  have h1 := (mem_boundaryIndices.1 hi).1
  have h2 := (mem_interiorIndices.1 hj).1
  omega

theorem eq_firstPart_union_secondPart : freeIndices Ch Inv = boundaryIndices Ch Inv ∪ interiorIndices Ch Inv := by
  ext j
  simp only [Finset.mem_union, mem_freeIndices, mem_boundaryIndices, mem_interiorIndices]
  have := Ch.5
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : (j : ℕ) < Ch.numBoundaryCoords
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨by omega, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨h1, h2⟩

theorem disjoint_firstPart_secondPart : Disjoint (boundaryIndices Ch Inv) (interiorIndices Ch Inv) := by
  rw [Finset.disjoint_left]
  intro j hb hi
  exact firstPart_secondPart_ne hb hi rfl

noncomputable def basisIndex (i : Fin (boundaryIndices Ch Inv).card) : Fin Ch.dim := ((boundaryIndices Ch Inv).equivFin.symm i : Fin Ch.dim)

theorem basisIndex_mem_firstPart (i : Fin (boundaryIndices Ch Inv).card) : basisIndex i ∈ boundaryIndices Ch Inv := by
  exact ((boundaryIndices Ch Inv).equivFin.symm i).2

theorem basisIndex_injective {i i' : Fin (boundaryIndices Ch Inv).card} (h : basisIndex i = basisIndex i') : i = i' := by
  exact (boundaryIndices Ch Inv).equivFin.symm.injective (Subtype.ext h)

noncomputable def invariantBasis : ToricBasis Ch where
  numCoords := (boundaryIndices Ch Inv).card
  numExtra := unitLatticeRank Ch Inv
  UnitIndex := interiorIndices Ch Inv
  finite_index := fun j hj => ⟨(mem_interiorIndices.1 hj).1, (mem_interiorIndices.1 hj).2.1⟩
  exponentVectors := Sum.elim (fun i => weightZeroVector Ch κ1 (basisIndex i)) (Sum.elim (fun j => weightZeroVector Ch κ1 j) (fun l => (unitLatticeBasis Ch Inv l : Fin Ch.dim → ℤ)))
  coefficients := Sum.elim (fun i => LinearMap.proj (basisIndex i)) (Sum.elim (fun j => LinearMap.proj (j : Fin Ch.dim))
    (fun l => ((unitLatticeBasis Ch Inv).coord l).comp (unitLatticeProj hκ0 hw)))
  mem_maximal := by
    rintro (i | j | l)
    · exact weight_weightZeroVector hκ0 hw _
    · exact weight_weightZeroVector hκ0 hw _
    · exact (unitLatticeBasis Ch Inv l).2.1
  dual := by
    classical
    have hπw : ∀ j ∈ freeIndices Ch Inv, unitLatticeProj hκ0 hw (weightZeroVector Ch κ1 j) = 0 := fun j hj => Subtype.ext (unitLatticeMap_weightZeroVector hκ0 hw hj)
    have hπb : ∀ l, unitLatticeProj hκ0 hw (unitLatticeBasis Ch Inv l : Fin Ch.dim → ℤ) = unitLatticeBasis Ch Inv l := fun l =>
      Subtype.ext (unitLatticeMap_of_mem hκ0 hw (unitLatticeBasis Ch Inv l).2)
    rintro (i | j | l) (i' | j' | l') <;>
      simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.proj_apply, LinearMap.comp_apply, reduceCtorEq,
        if_false, Sum.inl.injEq, Sum.inr.injEq]
    · rw [weightZeroVector_apply hκ0 (mem_of_mem_firstPart (basisIndex_mem_firstPart i))]
      by_cases h : i = i'
      · subst h; simp
      · rw [if_neg (fun h' => h (basisIndex_injective h')), if_neg h]
    · rw [weightZeroVector_apply hκ0 (mem_of_mem_firstPart (basisIndex_mem_firstPart i)), if_neg (firstPart_secondPart_ne (basisIndex_mem_firstPart i) j'.2)]
    · exact (unitLatticeBasis Ch Inv l').2.2 _ (mem_of_mem_firstPart (basisIndex_mem_firstPart i))
    · rw [weightZeroVector_apply hκ0 (mem_of_mem_secondPart j.2), if_neg (firstPart_secondPart_ne (basisIndex_mem_firstPart i') j.2).symm]
    · rw [weightZeroVector_apply hκ0 (mem_of_mem_secondPart j.2)]
      by_cases h : j = j'
      · subst h; simp
      · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]
    · exact (unitLatticeBasis Ch Inv l').2.2 _ (mem_of_mem_secondPart j.2)
    · rw [hπw _ (mem_of_mem_firstPart (basisIndex_mem_firstPart i')), map_zero]
    · rw [hπw _ (mem_of_mem_secondPart j'.2), map_zero]
    · rw [hπb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : l = l'
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
  span := by
    classical
    intro m hm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.proj_apply, LinearMap.comp_apply]
    have h1 : ∑ i : Fin (boundaryIndices Ch Inv).card, m (basisIndex i) • weightZeroVector Ch κ1 (basisIndex i) = ∑ j ∈ boundaryIndices Ch Inv, m j • weightZeroVector Ch κ1 j := by
      rw [← Finset.sum_coe_sort (boundaryIndices Ch Inv)]
      exact (boundaryIndices Ch Inv).equivFin.symm.sum_comp (fun x : boundaryIndices Ch Inv => m x • weightZeroVector Ch κ1 x)
    have h2 : ∑ j : interiorIndices Ch Inv, m j • weightZeroVector Ch κ1 j = ∑ j ∈ interiorIndices Ch Inv, m j • weightZeroVector Ch κ1 j :=
      Finset.sum_coe_sort (interiorIndices Ch Inv) (fun j => m j • weightZeroVector Ch κ1 j)
    have h3 : ∑ l, (unitLatticeBasis Ch Inv).coord l (unitLatticeProj hκ0 hw m) • (unitLatticeBasis Ch Inv l : Fin Ch.dim → ℤ) = unitLatticeMap Ch Inv κ1 m := by
      have := congrArg Subtype.val ((unitLatticeBasis Ch Inv).sum_repr (unitLatticeProj hκ0 hw m))
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      rw [← coe_unitLatticeProj hκ0 hw, ← this]
      rfl
    rw [h1, h2, h3, unitLatticeMap_apply hκ0 hw, hm, zero_smul, sub_zero, eq_firstPart_union_secondPart, Finset.sum_union disjoint_firstPart_secondPart]
    abel

theorem invariantBasis_monoid_eq : (invariantBasis hκ0 hw).exponentSet = {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0} := by
  classical
  ext m
  rw [ToricBasis.exponentSet.eq_1, ToricChart.invertedCone.eq_1]
  simp only [Set.mem_ofPred_eq, ToricBasis.coordShifted.eq_1, ToricBasis.unitShifted.eq_1]
  change (Ch.weight m = 0 ∧ (∀ i, 0 ≤ m (basisIndex i)) ∧ ∀ j : interiorIndices Ch Inv, 0 ≤ m j) ↔ _
  constructor
  · rintro ⟨hw0, hb, hi⟩
    refine ⟨fun j hj hjI => ?_, hw0⟩
    have hf : j ∈ freeIndices Ch Inv := mem_freeIndices.2 ⟨hj, hjI⟩
    rw [eq_firstPart_union_secondPart, Finset.mem_union] at hf
    rcases hf with hf | hf
    · have := hb ((boundaryIndices Ch Inv).equivFin ⟨j, hf⟩)
      simpa [basisIndex] using this
    · exact hi ⟨j, hf⟩
  · rintro ⟨hc, hw0⟩
    refine ⟨hw0, fun i => ?_, fun j => ?_⟩
    · have h := mem_freeIndices.1 (mem_of_mem_firstPart (basisIndex_mem_firstPart i))
      exact hc _ h.1 h.2
    · have h := mem_freeIndices.1 (mem_of_mem_secondPart j.2)
      exact hc _ h.1 h.2

end Desingularization.WeakFactorization.ChamberCharts.WeightZeroBasis
