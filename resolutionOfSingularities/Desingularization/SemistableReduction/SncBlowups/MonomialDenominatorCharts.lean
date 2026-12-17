import Desingularization.SemistableReduction.SncBlowups.InvariantBallStandardEtale
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

theorem exists_torusInvariantData_of_le {k : Type u} [Field k] (hB : SubalgebraSpectrumProperties k) (hW : CarriedDeformationsSeparablyAlgebraic k) (hPt : SeminormPointProperties k) {K : Type u} [Field K] [Algebra k K]
    {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {η : Desingularization.LogRegularModels.SeminormPoint k K} {A R₀ A' : Subalgebra k K}
    {P : List (LocalPresentation k K)} (hS : TorusInvariantData K₀ χ η A R₀ P) (hAA : A ≤ A') (hfg : A'.FG) (hv : ∀ f ∈ A', η.v f ≤ 1) :
    ∃ R₀', TorusInvariantData K₀ χ η A' R₀' P := by
  obtain ⟨R₀', hmem, hcen⟩ := hPt.cen_ex (A := A') (by rw [hS.val]; exact le_top) hv
  have hdom : Desingularization.LogRegularModels.Dominates R₀' R₀ := dominates_of_hasCenter hB hAA hS.mem hS.cen hmem hcen
  refine ⟨R₀', ⟨hS.val, hS.nt, hfg, fun x => ?_, hmem, hcen, hS.vars, hS.exists_isCoordinateTorus, fun p hp => ?_⟩⟩
  · obtain ⟨a, ha, b, hb, hb0, hx⟩ := hS.frac x
    exact ⟨a, hAA ha, b, hAA hb, hb0, hx⟩
  · obtain ⟨S, hSf⟩ := hS.fam p hp
    exact ⟨S, isFamilyAt_of_dominates hW hdom hSf⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
