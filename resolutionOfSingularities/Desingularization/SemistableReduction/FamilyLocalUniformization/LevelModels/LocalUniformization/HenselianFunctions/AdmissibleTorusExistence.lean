import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BaseFieldImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

namespace ThetaPushOnChart
section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem embedding_mem_of_gaussVariable_mem (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (E : IntermediateField k Ω) (hK : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (f : Ω) ∈ K → Y.Q f ∈ E)
    (hu : Y.u ∈ E) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) : Y.Q f ∈ E := by
  let L := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]
  let S : Subfield L := E.toSubfield.comap (Y.Q : L →+* Ω)
  let T : Subfield Ω := S.map (L.val : L →+* Ω)
  let T' : IntermediateField k Ω :=
    { carrier := T, mul_mem' := fun ha hb => T.mul_mem ha hb, one_mem' := T.one_mem,
      add_mem' := fun ha hb => T.add_mem ha hb, zero_mem' := T.zero_mem,
      algebraMap_mem' := fun x => ⟨algebraMap k L x, by
        show Y.Q (algebraMap k L x) ∈ E
        rw [AlgHom.commutes]; exact E.algebraMap_mem x, rfl⟩,
      inv_mem' := fun _ hx => T.inv_mem hx }
  have hBaseLeImage : K ≤ T' := fun z hz => ⟨⟨z, (le_sup_left : K ≤ L) hz⟩, hK _ hz, rfl⟩
  have huT : adjoin k (Set.range ![Y.u]) ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hu' : Y.u ∈ L := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ L) (subset_adjoin k _ ⟨0, rfl⟩)
    refine ⟨⟨Y.u, hu'⟩, ?_, rfl⟩
    show Y.Q ⟨Y.u, hu'⟩ ∈ E
    rw [Y.Q_u _ rfl]; exact hu
  obtain ⟨g, hg, hgf⟩ := (sup_le hBaseLeImage huT : L ≤ T') f.2
  have : g = f := Subtype.ext hgf
  rw [← this]; exact hg

theorem adjoinParams_gaussVariable_eq_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y) ![Y.u] = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.embedding_mem_of_gaussVariable_mem Y _ (fun f hf => ?_) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ ![Y.u] 0) f
    exact (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, rfl⟩)

theorem exists_parameterFamily_of_eq {L L' : IntermediateField k Ω} (e : L = L') {M : ℕ} {b : Fin M → Ω} (τ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L b) :
    ∃ τ' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L' b, τ'.g = τ.g ∧ (τ.HasGroupLaw → τ'.HasGroupLaw) := by
  subst e; exact ⟨τ, rfl, id⟩

end
end ThetaPushOnChart

section
variable {kk : Type u} [Field kk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a FF ℓA}

theorem exists_isAdmissibleTorus_of_standingHypotheses (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (hFE : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (h : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ τ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsAdmissibleTorus Y τ := by
  classical
  obtain ⟨hBig, hC⟩ := hHahnFieldIsLargeAndComplete kk gr κ p h.inf h.hahn
  have := hC
  have hKess : Algebra.EssFiniteType gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) := by
    have h0 := h.ess
    rw [IntermediateField.essFiniteType_iff] at h0 ⊢
    obtain ⟨t0, ht0⟩ := h0
    refine ⟨t0 ∪ Finset.univ.image T, ?_⟩
    rw [Finset.coe_union, adjoin_union, ht0, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hKQ : Algebra.EssFiniteType gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y) := by
    have := hKess
    exact Algebra.EssFiniteType.of_surjective
      ((Y.Q.comp (IntermediateField.inclusion (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]))).codRestrict
        (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y).toSubalgebra (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
      (by rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y ≤ Y.Q.fieldRange := fun z hz => by
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y).val (Fin.append a Y.c) 1 :=
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le hle (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_fieldRange_embedding Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianIsRestrictedPowerSeries Y h.ga)
  have hF := ((hFE hBig (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y) (N + X.e) (Fin.append a Y.c) hKQ hg1).1 1 ![Y.u] ![Y.ru]
    (fun i => by fin_cases i; exact Y.ru_pos) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.isGaussTuple_gaussVariable Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianIsRestrictedPowerSeries Y)).2.2 0
    (by have := h.e_pos; omega)
  obtain ⟨τ, ⟨l, hfix, hu⟩, hgrp⟩ := hF
  obtain ⟨τ', hg, hgrp'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.exists_parameterFamily_of_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.adjoinParams_gaussVariable_eq_fieldRange Y) τ
  refine ⟨τ', ⟨fun f hf => ?_, l, ?_⟩, hgrp' hgrp⟩
  · rw [hg]; exact hfix _ (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, rfl⟩)
  · rw [hg]; simpa using hu 0

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
