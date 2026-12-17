import Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModel
import Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.PrincipalModelRegularIffOffIdeal
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.SchemeModels.ResolutionOfFunctionFieldModel
import Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.BaseFieldToSections
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace StalkSpecialization
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_regularSystemOfParameters_of_normalCrossings (hSR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffRegularParameters k) {S₂ : Scheme.{u}} [IsIntegral S₂] (M₂ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S₂ k K) (w : S₂)
    (P : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (M₂.stalkSubalgebra w)) (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings P (M₂.stalkSubalgebra w)) (V : S₂.Opens)
    (hV : ∀ (w' : S₂) (_ : w' ⤳ w) (g : K), g ∈ M₂.stalkSubalgebra w → _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) (P (M₂.stalkSubalgebra w)) = _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) {g} →
      (w' ∈ V ↔ _root_.Desingularization.LogRegularModels.IsUnitIn (M₂.stalkSubalgebra w') g)) :
    ∃ (_ : IsRegularLocalRing (S₂.presheaf.stalk w)) (m : ℕ) (z : Fin m → S₂.presheaf.stalk w)
      (S : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
      ringKrullDim (S₂.presheaf.stalk w) = m ∧
      ∀ (w' : S₂) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (S₂.presheaf.stalkSpecializes h (∏ i ∈ S, z i)) := by
  have := Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isLocalRing_stalkSubalgebra M₂ w
  obtain ⟨hreg, m, z, s, hspan, hdim, hrad⟩ := (hSR K P (M₂.stalkSubalgebra w) hpt).1 hs
  let e := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M₂ w
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), s, ?_, ?_, ?_⟩
  · have h1 : Ideal.map e.symm (Ideal.span (Set.range z)) = Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hspan]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro w' h
    have hg : Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M₂ w (∏ i ∈ s, e.symm (z i)) = ((∏ i ∈ s, z i : M₂.stalkSubalgebra w) : K) := by
      rw [← Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.coe_stalkEquivStalkSubalgebra, map_prod]
      simp [e]
    rw [Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isUnit_iff_isUnit_stalkToField M₂ w']
    erw [Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.stalkToField_stalkSpecializes M₂ h]
    rw [hg]
    exact hV w' h _ (∏ i ∈ s, z i : M₂.stalkSubalgebra w).2 hrad
end StalkSpecialization
end Desingularization.SemistableReduction.SchemeModels
