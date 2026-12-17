import Desingularization.LogResolution.RegularSystemMonomials.SpecializationOrder
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIso_stalkMap_of_isIso_restrict {Y W : Scheme.{u}} (π : W ⟶ Y) (U : Y.Opens) [IsIso (π ∣_ U)] (z : W)
    (hz : π.base z ∈ U) : IsIso (π.stalkMap z) := by
  have h1 : IsIso ((π ∣_ U).stalkMap ⟨z, hz⟩) := ((isIso_iff_isIso_stalkMap _).mp inferInstance).2 _
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap π U ⟨z, hz⟩)).mp h1

theorem pt_eq_of_isIso_restrict [Desingularization.PerfectBaseField k] {Y W : Scheme.{u}} [IsIntegral Y] [IsIntegral W] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K)
    (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (π : W ⟶ Y) (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M₀ M' π)
    (hdom : ∀ w, _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) (U : Y.Opens) [IsIso (π ∣_ U)] (z : W)
    (hz : π.base z ∈ U) : M'.stalkSubalgebra z = M₀.stalkSubalgebra (π.base z) := by
  have := isIso_stalkMap_of_isIso_restrict π U z hz
  apply le_antisymm
  · rw [SemistableReduction.SchemeModels.FunctionFieldModel.stalkSubalgebra.eq_1]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (π.stalkMap z)).2 a
    have hb := hC z b
    dsimp only
    erw [hb]
    rw [SemistableReduction.SchemeModels.FunctionFieldModel.stalkSubalgebra.eq_1]
    exact Algebra.subset_adjoin ⟨b, rfl⟩
  · exact (hdom z).1

theorem exists_preimage_of_isIso_restrict {Y W : Scheme.{u}} (π : W ⟶ Y) (U : Y.Opens) [IsIso (π ∣_ U)] (y : Y) (hy : y ∈ U) :
    ∃ z : W, π.base z = y := by
  have hb : IsIso (π ∣_ U).base := ((isIso_iff_isIso_stalkMap _).mp inferInstance).1
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (π ∣_ U).base).2 ⟨y, hy⟩
  refine ⟨x.1, ?_⟩
  have := morphismRestrict_base_coe π U x
  have hx' := congrArg Subtype.val hx
  exact this.symm.trans hx'

theorem mem_closure_preimage_iff_pt_le [Desingularization.PerfectBaseField k] {Y W : Scheme.{u}} [IsIntegral Y] [IsIntegral W] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K)
    (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (π : W ⟶ Y) (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M₀ M' π)
    (hdom : ∀ w, _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) (U : Y.Opens) (hiso : IsIso (π ∣_ U)) (T : Set Y)
    {h : ℕ} (η : Fin h → Y) (hT : ∀ y, y ∈ T ↔ ∃ i, η i ⤳ y) (hηU : ∀ i, η i ∈ U) (w : W) :
    w ∈ closure (π.base ⁻¹' (T ∩ (U : Set Y))) ↔ ∃ i, M'.stalkSubalgebra w ≤ M₀.stalkSubalgebra (η i) := by
  have := hiso
  have hz : ∀ i, ∃ z : W, π.base z = η i := fun i => exists_preimage_of_isIso_restrict π U (η i) (hηU i)
  choose z hzη using hz
  have hzU : ∀ i, π.base (z i) ∈ U := fun i => (hzη i).symm ▸ hηU i
  have hpt : ∀ i, M'.stalkSubalgebra (z i) = M₀.stalkSubalgebra (η i) := fun i => by
    rw [pt_eq_of_isIso_restrict M₀ M' π hC hdom U (z i) (hzU i), hzη i]
  have key : w ∈ closure (π.base ⁻¹' (T ∩ (U : Set Y))) ↔ ∃ i, z i ⤳ w := by
    constructor
    · intro hw
      have hsub : π.base ⁻¹' (T ∩ (U : Set Y)) ⊆ ⋃ i, closure {z i} := by
        rintro x ⟨hxT, hxU⟩
        obtain ⟨i, hi⟩ := (hT _).1 hxT
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        rw [← specializes_iff_mem_closure]
        have h1 : (π ∣_ U).base ⟨z i, hzU i⟩ ⤳ (π ∣_ U).base ⟨x, hxU⟩ := by
          erw [subtype_specializes_iff, morphismRestrict_base_coe, morphismRestrict_base_coe]
          show π.base (z i) ⤳ π.base x
          rw [hzη i]
          exact hi
        have h2 := (π ∣_ U).isOpenEmbedding.isInducing.specializes_iff.1 h1
        erw [subtype_specializes_iff] at h2
        exact h2
      have hcl : IsClosed (⋃ i, closure ({z i} : Set W)) := isClosed_iUnion_of_finite (fun i => isClosed_closure)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (closure_minimal hsub hcl hw)
      exact ⟨i, specializes_iff_mem_closure.2 hi⟩
    · rintro ⟨i, hi⟩
      have hmem : z i ∈ π.base ⁻¹' (T ∩ (U : Set Y)) :=
        ⟨(hT _).2 ⟨i, by simpa [hzη i] using (specializes_rfl : η i ⤳ η i)⟩, hzU i⟩
      exact closure_mono (Set.singleton_subset_iff.2 hmem) (specializes_iff_mem_closure.1 hi)
  rw [key]
  refine exists_congr fun i => ?_
  rw [← hpt i, pt_le_iff_specializes]

end Desingularization.LogResolution.RegularSystemMonomials
