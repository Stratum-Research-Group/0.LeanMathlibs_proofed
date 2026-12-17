import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.ComparisonRings
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

namespace NormComparison

variable {k P : Type u} [Field k] [CommRing P] [Algebra k P] {κ : Type u} [Field κ] [Algebra k κ]

private theorem hahnNorm_nonneg_aux (z : HahnRing κ) : 0 ≤ hahnNorm z := by
  unfold hahnNorm
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private theorem hahnNorm_le_one_aux (z : HahnRing κ) : hahnNorm z ≤ 1 := by
  unfold hahnNorm
  split_ifs
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos]
    exact NNReal.coe_nonneg _

theorem normSup_nonneg (y : P →ₐ[k] HahnRing κ) (G : Set P) : 0 ≤ setNorm y G := by
  unfold setNorm
  apply Real.sSup_nonneg
  rintro _ ⟨a, -, rfl⟩
  exact hahnNorm_nonneg_aux _

theorem le_normSup (y : P →ₐ[k] HahnRing κ) {G : Set P} {x : P} (hx : x ∈ G) : hahnNorm (y x) ≤ setNorm y G := by
  unfold setNorm
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨a, -, rfl⟩
    exact hahnNorm_le_one_aux _
  · exact ⟨x, hx, rfl⟩

end NormComparison

end

end Desingularization.FunctorialResolution.JetTubes
