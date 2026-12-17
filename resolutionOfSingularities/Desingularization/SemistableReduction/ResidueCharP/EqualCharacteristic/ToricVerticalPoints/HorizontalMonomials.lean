import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.VerticalLocalToric
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundaryComponentValuation
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra vk.integer K) {a : k} (h : vk a ≤ 1) : algebraMap k K a ∈ R :=
  R.algebraMap_mem (⟨a, h⟩ : vk.integer)

theorem isUnitIn_algebraMap_of_not_isVertical {R : Subalgebra vk.integer K} (hv : ¬ IsVertical R) {a : k} (ha0 : a ≠ 0) (ha : vk a < 1) :
    IsUnitIn R (algebraMap k K a) := by
  by_contra hu
  exact hv ⟨a, ha0, ha, algebraMap_mem_of_valuation_le_one R ha.le, hu⟩

theorem not_isVertical_of_le {R R' : Subalgebra vk.integer K} (hle : R ≤ R') (hv : ¬ IsVertical R) : ¬ IsVertical R' := by
  rintro ⟨a, ha0, ha, hn⟩
  exact hn.2 (isUnitIn_of_le hle (isUnitIn_algebraMap_of_not_isVertical hv ha0 ha))

theorem isCoherentIdealSheaf_pullback (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (h : IsGoodAtVerticalPoints X π₀ V) :
    IsCoherentIdealSheaf V (pullback X π₀) :=
  (hI.pull_idl h.1 (isOpenSubspace_self hVr h.2.2.1) h.2.2.2.1 h.2.1).1

theorem isUnitIn_of_mem_monomials_of_not_isVertical {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (h : IsGoodAtVerticalPoints X π₀ V) {R : Subalgebra vk.integer K}
    (hR : R ∈ V) (hv : ¬ IsVertical R) {m : K} (hm : m ∈ monomials (pullback X π₀) R) : IsUnitIn R m := by
  obtain ⟨c, hc0, hc1, hrad⟩ := h.2.2.2.2.2
  have hcu := isUnitIn_algebraMap_of_not_isVertical hv hc0 hc1
  have hcR : algebraMap k K c ∈ radical R (pullback X π₀ R) := by
    rw [hrad R hR]
    exact subset_radical (Set.singleton_subset_iff.2 hcu.1) (Set.mem_singleton _)
  obtain ⟨_, n, hn⟩ := hcR
  exact isUnitIn_of_mem_radical_singleton hm.1 (span_subset_radical hm.2.2 hn) (isUnitIn_pow hcu n)

theorem isVertical_of_isBoundaryComponent {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (h : IsGoodAtVerticalPoints X π₀ V) {ξ : Subalgebra vk.integer K}
    (hξ : ξ ∈ V) (hc : IsBoundaryComponent (pullback X π₀) ξ) : IsVertical ξ := by
  by_contra hv
  obtain ⟨g, hg, hgu, _⟩ := hc.2
  exact hgu (isUnitIn_of_mem_monomials_of_not_isVertical h hξ hv hg)

theorem componentsThrough_eq_empty_of_not_isVertical {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (h : IsGoodAtVerticalPoints X π₀ V) {R : Subalgebra vk.integer K}
    (hv : ¬ IsVertical R) : componentsThrough V (pullback X π₀) R = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ξ hξ => ?_
  exact not_isVertical_of_le hξ.2.1 hv (isVertical_of_isBoundaryComponent h hξ.1 hξ.2.2)

theorem isVertical_of_pullback_subset_nonunitsIn (hB : SpecLocalizationProperties vk) {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (h : IsGoodAtVerticalPoints X π₀ V)
    {ξ : Subalgebra vk.integer K} (hξ : ξ ∈ V) (hloc : IsLocalSubalgebra ξ) (hc : pullback X π₀ ξ ⊆ nonunitsIn ξ) : IsVertical ξ := by
  by_contra hv
  obtain ⟨c, hc0, hc1, hrad⟩ := h.2.2.2.2.2
  have hcu := isUnitIn_algebraMap_of_not_isVertical hv hc0 hc1
  have hcR : algebraMap k K c ∈ radical ξ (pullback X π₀ ξ) := by
    rw [hrad ξ hξ]
    exact subset_radical (Set.singleton_subset_iff.2 hcu.1) (Set.mem_singleton _)
  obtain ⟨_, n, hn⟩ := hcR
  have hmem : algebraMap k K c ^ n ∈ nonunitsIn ξ := by
    rw [← hB.nonU_add hloc]
    exact Submodule.span_mono hc hn
  exact hmem.2 (isUnitIn_pow hcu n)

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
