import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationAbsoluteValue
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ResidueAlgIndependent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ResidueTranscendenceDegree
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GaussNorm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

open Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations in
theorem VertexValuationsFinite.finite_setOf_isResidueAlgIndependent {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (hess : Algebra.EssFiniteType g.Eb K) {n : ℕ} (hn : Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard g.Eb K n) (W : Fin n → K) :
    {w : Valuation K ℝ≥0 | (∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) ∧ Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W}.Finite := by
  by_cases hne : ∃ w₀ : Valuation K ℝ≥0, (∀ c : g.Eb, w₀ (algebraMap g.Eb K c) = g.vE c) ∧ Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w₀ W
  swap
  · refine Set.Finite.subset Set.finite_empty fun w hw => hne ⟨w, hw⟩
  obtain ⟨w₀, hw₀, hW₀⟩ := hne
  have hind := _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.algebraicIndependent_of_isResidueAlgIndependent w₀ hw₀ W hW₀
  obtain ⟨b, hb⟩ := hn
  have hbasis : IsTranscendenceBasis g.Eb W :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [← hb.lift_cardinalMk_eq_trdeg])
  let F := IntermediateField.adjoin g.Eb (Set.range W)
  have : Algebra.IsAlgebraic F K := hbasis.isAlgebraic_field
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp g.Eb F K
  have : FiniteDimensional F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine Desingularization.SemistableReduction.LevelSubrings.finite_of_eq_on_algebraMap_of_finiteDimensional (F := F) _ ?_ (algebraMap g.Eb F g.π) ?_
  · rintro w ⟨hw, hW⟩ w' ⟨hw', hW'⟩ c
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff g.Eb W c.1).1 c.2
    have e1 : algebraMap F K c = c.1 := rfl
    rw [e1, e, map_div₀, map_div₀, _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.valuation_aeval_eq_gaussNorm w hw W hW, _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.valuation_aeval_eq_gaussNorm w hw W hW, _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.valuation_aeval_eq_gaussNorm w' hw' W hW', _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.valuation_aeval_eq_gaussNorm w' hw' W hW']
  · rintro w ⟨hw, -⟩
    have e1 : algebraMap F K (algebraMap g.Eb F g.π) = algebraMap g.Eb K g.π := rfl
    rw [e1, hw]
    exact ⟨by rw [Ne, map_eq_zero]; exact g.π_ne, g.π_lt⟩

theorem vertexValuationsFinite : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VertexValuationsFinite.{u} := by
  intro kk _ _ g K _ _ A hA hF
  classical
  have hess := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hA hF
  by_cases hn : ∃ n, Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard g.Eb K n
  swap
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro w ⟨-, -, n, W, h, -⟩
    exact hn ⟨n, h⟩
  obtain ⟨n, hn⟩ := hn
  obtain ⟨s, hs⟩ := hA
  let a : Fin s.card → K := fun j => (s.equivFin.symm j).1
  have hra : Set.range a = (s : Set K) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (s.equivFin.symm j).2
    · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp [a]⟩
  refine Set.Finite.subset (Set.finite_iUnion fun τ : Fin n → Fin s.card => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VertexValuationsFinite.finite_setOf_isResidueAlgIndependent g K hess hn (a ∘ τ)) ?_
  rintro w ⟨hw, hle, n', W, hn', hWA, hW⟩
  obtain rfl := Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation.eq_of_hasTranscendenceBasisOfCard hn hn'
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.LevelSubrings.VertexValuationsFinite.exists_isResidueAlgIndependent_comp_of_mem_adjoin w hw a
    (fun j => hle _ (by rw [← hs]; exact Algebra.subset_adjoin (s.equivFin.symm j).2)) W
    (fun i => by rw [hra, hs]; exact hWA i) hW
  exact Set.mem_iUnion.2 ⟨τ, hw, hτ⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
