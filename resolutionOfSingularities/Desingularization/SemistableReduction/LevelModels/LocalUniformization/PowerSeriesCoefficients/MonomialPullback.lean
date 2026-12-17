import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueImageLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem span_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ a b => exact R.add_mem a b
  | smul r x _ a => exact R.mul_mem r.2 a

theorem isLocalSubalgebra_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨O, -, hRO, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.mp hRO).1

theorem isEssentiallyFiniteType_of_mem (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) : IsEssentiallyFiniteType R := by
  obtain ⟨O, hO, hRO, -⟩ := hV.pt hX hR
  exact ⟨O, hO.1, hO.2.1, hRO⟩

theorem idealSheaf_apply_subset (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSO, -, hS⟩ := hJ O hO hOX
  rw [hS R hRO]
  exact span_subset (hSO.trans (hB.spec_iff.mp hRO).2.1)

theorem one_mem_of_isUnitIn (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) {f : K} (hf : f ∈ J R) (hu : IsUnitIn R f) : (1 : K) ∈ J R := by
  obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
  obtain ⟨S, -, -, -, hS⟩ := hJ O hO hOX
  rw [hS R hRO] at hf ⊢
  have := mul_mem_span hu.2.2 hf
  rwa [inv_mul_cancel₀ hu.2.1] at this

theorem mem_monomials_pullback_of_span_eq_singleton (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} (hz : z ∈ X)
    (hloc : IsLocalSubalgebra z) {g m : K} (hg : π z = span z {g}) (hm : m ∈ z) (hm0 : m ≠ 0) (hgm : g ∈ radical z {m}) :
    m ∈ monomials (pullback X π) z := by
  refine ⟨hm, hm0, ?_⟩
  refine span_subset_radical le_rfl (fun f hf => ?_) hm
  obtain ⟨R, hR, hdom, hfR⟩ := hf
  have hRz : R = z := hV.dom_eq hX hR hz hloc hdom ⟨le_refl _, subset_refl _⟩
  subst hRz
  rw [hg] at hfR
  exact span_subset_radical le_rfl (Set.singleton_subset_iff.mpr hgm) hm hfR

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
