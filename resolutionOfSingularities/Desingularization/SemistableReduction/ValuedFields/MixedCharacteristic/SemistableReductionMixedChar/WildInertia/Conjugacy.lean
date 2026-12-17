import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.KummerRootValuation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.UnramifiedRootValuation
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem IsFiniteNormalFieldTower.le {K M : IntermediateField k Ω} (h : IsFiniteNormalFieldTower K M) : K ≤ M := by
  obtain ⟨g, -, rfl⟩ := h
  intro x hx
  exact (adjoin K (g.rootSet Ω)).algebraMap_mem ⟨x, hx⟩

theorem IsFiniteNormalFieldTower.of_le {K K' M : IntermediateField k Ω} (h : IsFiniteNormalFieldTower K M) (h1 : K ≤ K') (h2 : K' ≤ M) : IsFiniteNormalFieldTower K' M := by
  obtain ⟨g, hg, hM⟩ := h
  refine ⟨g.map (inclusion h1).toRingHom, (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hg, ?_⟩
  have hS : (g.map (inclusion h1).toRingHom).rootSet Ω = g.rootSet Ω := by
    simp only [rootSet, aroots, Polynomial.map_map]
    rfl
  rw [hS, restrictScalars_adjoin]
  rw [restrictScalars_adjoin] at hM
  apply le_antisymm
  · rw [hM]
    exact adjoin.mono _ _ _ (Set.union_subset_union_left _ h1)
  · rw [adjoin_le_iff]
    refine Set.union_subset h2 ?_
    rw [hM]
    exact Set.subset_union_right.trans (subset_adjoin _ _)

theorem IsFiniteNormalFieldTower.exists_witness [IsAlgClosed Ω] [CharZero k] {K M : IntermediateField k Ω} (h : IsFiniteNormalFieldTower K M) :
    ∃ M' : IntermediateField K Ω, M = M'.restrictScalars k ∧ FiniteDimensional K M' ∧ IsGalois K M' := by
  obtain ⟨g, -, hM⟩ := h
  have hsp : IsSplittingField K (adjoin K (g.rootSet Ω)) g :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hn : Normal K (adjoin K (g.rootSet Ω)) := Normal.of_isSplittingField g
  exact ⟨_, hM, IsSplittingField.finiteDimensional _ g, ⟨⟩⟩

section
variable {K : IntermediateField k Ω} (M' : IntermediateField K Ω)

theorem isConj_of_algEquiv (σ : M' ≃ₐ[K] M') (x : M') : aeval ((σ x : M') : Ω) (minpoly K (x : Ω)) = 0 := by
  have h1 : minpoly K (x : Ω) = minpoly K x := (minpoly.algebraMap_eq (algebraMap M' Ω).injective x)
  have h2 : aeval (σ x) (minpoly K x) = 0 := by
    rw [← AlgEquiv.coe_algHom, aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [h1]
  have := congrArg (algebraMap M' Ω) h2
  rwa [← aeval_algebraMap_apply, map_zero] at this

theorem exists_algEquiv_of_isConj [Normal K M'] (x : M') {x' : Ω} (h : aeval x' (minpoly K (x : Ω)) = 0) :
    ∃ σ : M' ≃ₐ[K] M', ((σ x : M') : Ω) = x' := by
  have hn : Normal K M' := inferInstance
  have h1 : minpoly K (x : Ω) = minpoly K x := (minpoly.algebraMap_eq (algebraMap M' Ω).injective x)
  rw [h1] at h
  have hx : IsIntegral K x := hn.isIntegral x
  obtain ⟨y, hy⟩ := (hn.splits x).mem_range_of_isRoot (map_ne_zero (minpoly.ne_zero hx)) (i := algebraMap M' Ω) (x := x') (by
    rw [IsRoot, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map, ← aeval_def]; exact h)
  have hy0 : aeval y (minpoly K x) = 0 := by
    apply (algebraMap M' Ω).injective
    rw [map_zero, ← aeval_algebraMap_apply, hy]; exact h
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hx.isAlgebraic hy0
  exact ⟨σ, by rw [hσ]; exact hy⟩

theorem of_mulEquiv [Algebra.IsIntegral K M'] (hK : HasIsomorphicValueGroup w K) (σ : M' ≃ₐ[K] M') (x : M') :
    (w.comap (algebraMap M' Ω)) (σ x) = (w.comap (algebraMap M' Ω)) x :=
  hK (x : Ω) (σ x : M') ((Algebra.IsIntegral.isIntegral (R := K) x).map (IsScalarTower.toAlgHom K M' Ω)) (isConj_of_algEquiv M' σ x)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
