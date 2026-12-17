import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.SemistableModelDefs
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

open IsLocalRing Module

theorem isFieldOrDvrOfRegularDimLeOne : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsFieldOrDvrOfRegularDimLeOne.{u} := by
  intro R _ _ _ hdim
  by_cases hF : IsField R
  · exact Or.inl hF
  right
  have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  have h0 : finrank (ResidueField R) (CotangentSpace R) ≠ 0 := by
    rw [Ne, finrank_cotangentSpace_eq_zero_iff]
    exact hF
  have h1 : finrank (ResidueField R) (CotangentSpace R) ≤ 1 := by
    have hle : (finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) ≤ 1 := by
      rw [hreg]
      exact hdim
    exact_mod_cast hle
  have h2 : finrank (ResidueField R) (CotangentSpace R) = 1 := by omega
  exact ((IsDiscreteValuationRing.TFAE R hF).out 1 6).mpr h2

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
