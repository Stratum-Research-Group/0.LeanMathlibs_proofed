import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap
import Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.IsometricExtensions.NormResidue
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.LogResolution.IsometricExtensions.RealHahnSeriesField
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.HahnEmbedding.TransformedEmbedding
open Set IntermediateField Cardinal
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace LargeResidueField
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
theorem norm_algebraMap_realHahnSeries_eq_one (c : k) (hc : c ≠ 0) : ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1 := by
  rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
  exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero ((algebraMap k κ).injective.ne_iff.2 hc |>.trans_eq (map_zero _) |> fun h => by
    simpa using h)

theorem mk_residueField_valuationSubring_eq (κ : Type u) [Field κ] :
    Cardinal.mk (IsLocalRing.ResidueField (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)).valuationSubring) = Cardinal.mk κ := by
  refine le_antisymm (mk_le_of_surjective (f := fun a : κ => IsLocalRing.residue (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)).valuationSubring
    ⟨Desingularization.AbsorbingWords.RealHahnSeries.C a, by exact_mod_cast Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a⟩) fun x => ?_) (Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.card_le_card_normResidueField κ)
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective x
  refine ⟨x.coeff 0, ?_⟩
  have hx1 : ‖x‖ ≤ 1 := by exact_mod_cast hx
  show IsLocalRing.residue _ _ = IsLocalRing.residue _ _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have : ‖Desingularization.AbsorbingWords.RealHahnSeries.C (x.coeff 0) - x‖ < 1 := Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_one_iff.2 fun δ hδ => by
    rcases hδ.eq_or_lt with rfl | h
    · simp
    · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, Desingularization.AbsorbingWords.RealHahnSeries.norm_le_one_iff.1 hx1 δ h, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h.ne, sub_zero]
  exact_mod_cast this

theorem isSmall_iff_mk_lt (hκ : ℵ₀ < Cardinal.mk κ) {L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} :
    IsSmall L ↔ Cardinal.mk L < Cardinal.mk κ := by
  rw [IsSmall, mk_residueField_valuationSubring_eq]
  exact ⟨fun h => (le_max_left _ _).trans_lt h, fun h => max_lt h hκ⟩
end LargeResidueField

theorem isLargeHahnField_realHahnSeries (k κ : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (hκ : ℵ₀ < Cardinal.mk κ) :
    IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  refine ⟨fun c hc => LargeResidueField.norm_algebraMap_realHahnSeries_eq_one c hc, fun L hL => Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension.exists_algEquiv_extend_isometry hκ L ((LargeResidueField.isSmall_iff_mk_lt hκ).1 hL),
    fun L hL => Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension.exists_gauss_valuation_le hκ L ((LargeResidueField.isSmall_iff_mk_lt hκ).1 hL), (LargeResidueField.isSmall_iff_mk_lt hκ).2 (lt_of_le_of_lt ?_ hκ)⟩
  have h1 : Cardinal.mk k ≤ Cardinal.mk (Subfield.closure (∅ : Set k)) :=
    mk_le_of_injective (f := fun c => ⟨c, by rw [Subfield.closure_empty]; exact Desingularization.LogResolution.IsPerfectPrimeField.prime c⟩)
      fun _ _ h => Subtype.mk.inj h
  refine (mk_le_of_surjective (f := algebraMap k (⊥ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) (botEquiv k (Desingularization.AbsorbingWords.RealHahnSeries κ)).symm.surjective).trans
    (h1.trans ((Subfield.cardinalMk_closure_le_max _).trans (by simp)))

theorem hahnFieldIsLargeComplete : HahnFieldIsLargeComplete.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf
  exact ⟨isLargeHahnField_realHahnSeries k κ hinf, inferInstance⟩

end Desingularization.LogResolution.AdditiveWords
