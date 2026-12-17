import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.DominatingPrincipalPoints
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace DominatingModel
open Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem toModelSpace_subset_blowup (hDU : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatedPointUnique k) (hPL : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalRingMemSpec k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).toModelSpace ⊆ Desingularization.SemistableReduction.SchemeModels.blowup M.toModelSpace (M.toIdealSheaf I) := by
  rintro _ ⟨x', rfl⟩
  obtain ⟨t, htJ, ht0, hteq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.exists_spanIn_toIdealSheaf_eq_singleton M f U0 hU0 hDU hPL I hf x'
  have hJ : M.toIdealSheaf I (M.stalkSubalgebra (f.base x')) ⊆ Desingularization.LogRegularModels.spanIn ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x') {t} := fun z hz => by
    rw [← hteq]; exact Submodule.subset_span hz
  have hTR' := Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.adjoin_div_le (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense_stalkSubalgebra_dominates M f U0 hU0 x').1 ht0 hJ
  have hlocR' := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.isLocalSubalgebra_stalkSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) hPL x'
  obtain ⟨R0, ⟨hR0, hdom0⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hlocR' hTR'
  have hStalkLeAdjoin : M.stalkSubalgebra (f.base x') ≤ Algebra.adjoin k ((M.stalkSubalgebra (f.base x') : Set K) ∪
      (fun g => g / t) '' M.toIdealSheaf I (M.stalkSubalgebra (f.base x'))) := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hd0 : Desingularization.LogRegularModels.Dominates R0 (M.stalkSubalgebra (f.base x')) := Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.dominates_of_le_of_mem_spec hStalkLeAdjoin hR0 hdom0 (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense_stalkSubalgebra_dominates M f U0 hU0 x')
  have : IsLocalRing R0 := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR0).1
  have hJ0 : Desingularization.LogRegularModels.spanIn R0 (M.toIdealSheaf I (M.stalkSubalgebra (f.base x'))) = Desingularization.LogRegularModels.spanIn R0 {t} :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.spanIn_eq_singleton_of_subset (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.subset_spanIn_singleton_of_adjoin_le ht0 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR0)) htJ
  have htR0 : t ∈ R0 := hd0.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.toIdealSheaf_subset_stalkSubalgebra M hDU hPL I _ htJ)
  obtain ⟨y', hfy, hdy⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.exists_dominates_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf _ R0 hd0 t htR0 ht0 hJ0
  have hxy : x' = y' := hDU K S' (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x') x' y'
    (hPL K S' (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x') (Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _) (Desingularization.SemistableReduction.SchemeModels.Domination.dominates_trans hdy hdom0)
  subst hxy
  have hR0eq : R0 = (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x' := le_antisymm hdom0.1 hdy.1
  exact ⟨M.stalkSubalgebra (f.base x'), ⟨f.base x', rfl⟩, t, htJ, ht0, hR0eq ▸ hR0, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense_stalkSubalgebra_dominates M f U0 hU0 x'⟩

end
end DominatingModel
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
