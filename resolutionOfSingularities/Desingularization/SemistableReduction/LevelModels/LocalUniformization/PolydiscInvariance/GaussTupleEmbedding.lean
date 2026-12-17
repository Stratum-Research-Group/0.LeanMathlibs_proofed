import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

namespace MapBoundedAlgebraicSeries

theorem essFiniteType_of_isPurelyTranscendentalBy {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
    (i : K →ₐ[k] K') (v : Fin s → K') (hV : IsPurelyTranscendentalBy i v) (hK : Algebra.EssFiniteType k K) :
    Algebra.EssFiniteType k K' := by
  classical
  obtain ⟨t, ht⟩ := (IntermediateField.fg_top_iff (F := k) (E := K)).mpr hK
  rw [← IntermediateField.fg_top_iff]
  refine ⟨t.image i ∪ Finset.univ.image v, top_le_iff.mp ?_⟩
  rw [← hV.2]
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro x (⟨y, rfl⟩ | ⟨b, rfl⟩)
  · have hy : y ∈ IntermediateField.adjoin k (t : Set K) := ht ▸ IntermediateField.mem_top
    have h2 : i y ∈ (IntermediateField.adjoin k (t : Set K)).map i := ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at h2
    refine IntermediateField.adjoin.mono k _ _ ?_ h2
    rintro z ⟨w, hw, rfl⟩
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
    exact Or.inl ⟨w, hw, rfl⟩
  · exact IntermediateField.subset_adjoin k _ (by simp)

theorem isGaussTuple_comp_embedding {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω) {M N : ℕ} (a : Fin N → Ω) (e : Fin M ↪ Fin N)
    (h : IsGaussTuple w Q a 1) : IsGaussTuple w Q (fun j => a (e j)) 1 := by
  classical
  refine ⟨fun j => by simpa using h.1 (e j), fun p d => ?_⟩
  have h2 := h.2 (MvPolynomial.rename e p) (d.mapDomain e)
  rw [MvPolynomial.coeff_rename_mapDomain e e.injective, MvPolynomial.eval₂_rename] at h2
  simpa [Function.comp_def] using h2

end MapBoundedAlgebraicSeries
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
