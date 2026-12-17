import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupDomination
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelSemistability
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem chartsSemistable_of_levelSemistable (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hDn : ExistsIdealFormOfCosupportInSpecialFiber.{u}) (hPt : FormModelVerticalPointsBijective.{u}) (hNL : ExistsFormModelBlowupOfReducedSpecialFiber.{u}) (hRed : UniformizerSpanRadicalOfSemistable.{u})
    (hLS : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelSemistable.{u}) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ChartsSemistable.{u} := by
  intro p _ kk _ _ _ g hR h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI hJ i
  obtain ⟨hLev, hSS⟩ :=
    hLS p kk g hR h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI hJ i
  obtain ⟨s⟩ := hSp kk g (K i) (L i) (V i) (hV i) (isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1)
  obtain ⟨𝔍, h𝔍, -, hD⟩ := hDn kk g (K i) (L i) (V i) s (𝔨 i) (hV i) (hJ i).1 (hJ i).2 hLev
  have hred : ∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍, ∀ (y : (L i).FormField) (m : ℕ), y ∈ S' →
      y ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' {(L i).uniformizerForm} → 0 < m →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' {(L i).uniformizerForm} := by
    intro S' hS' y m hy hym hm
    by_cases hv : (L i).uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S'
    · have hh := hSS s 𝔍 h𝔍 hD S' hS' hv
      exact hRed p kk g (K i) (L i) S' hh.1 (isSemistableForm_of_isSemistableAtLevel hh.2) y m hy hym hm
    · have hp : (L i).uniformizerForm ∈ S' :=
        S'.algebraMap_mem (⟨(L i).subfieldUniformizer, (L i).lt.le⟩ : (L i).valuation.integer)
      have hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S' (L i).uniformizerForm := by
        by_contra hnu
        exact hv ⟨hp, hnu⟩
      have hy' : y = (⟨y * ((L i).uniformizerForm)⁻¹, S'.mul_mem hy hu.2.2⟩ : S') • (L i).uniformizerForm := by
        show y = y * ((L i).uniformizerForm)⁻¹ * (L i).uniformizerForm
        rw [mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]
      rw [hy']
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨s', hs'⟩ := hNL kk g hR (K i) (L i) (V i) s (𝔨 i) 𝔍 (hV i) (hJ i).1 h𝔍 hD hred
  refine ⟨isSeparatedVariety_normalizedBlowup p (hV i) (𝔨 i) s', s'.cov, fun R hRn hRv =>
    ⟨(hPt kk g (K i) _ (L i) s' (isSeparatedVariety_normalizedBlowup p (hV i) (𝔨 i) s')).1 R hRn hRv, ?_⟩⟩
  have hmem : (L i).restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍 := hs' ▸ s'.sub R hRn
  refine (hSS s 𝔍 h𝔍 hD _ hmem ⟨?_, ?_⟩).2
  · show (L i).incl (L i).uniformizerForm ∈ R
    rw [inclusion_uniformizerForm_eq_algebraMap]
    exact algebraMap_mem_subalgebra_of_valuation_le_one g R _ (L i).lt.le
  · rintro ⟨-, -, hinv⟩
    have hinv' : (algebraMap g.Eb (K i) (L i).ϖ)⁻¹ ∈ R := by
      have h0 : (L i).incl ((L i).uniformizerForm)⁻¹ ∈ R := hinv
      rwa [map_inv₀, inclusion_uniformizerForm_eq_algebraMap] at h0
    obtain ⟨N, e, he, hN⟩ := (L i).exists_uniformizer_pow_eq_ground_uniformizer_mul
    apply hRv.2
    refine ⟨hRv.1, (map_ne_zero _).2 g.π_ne, ?_⟩
    have h1 : (algebraMap g.Eb (K i) g.π)⁻¹ =
        algebraMap g.Eb (K i) e * ((algebraMap g.Eb (K i) (L i).ϖ)⁻¹) ^ N := by
      have hπ : algebraMap g.Eb (K i) g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
      have hϖ : algebraMap g.Eb (K i) (L i).ϖ ≠ 0 := (map_ne_zero _).2 (L i).ne
      have h2 : algebraMap g.Eb (K i) (L i).ϖ ^ N =
          algebraMap g.Eb (K i) g.π * algebraMap g.Eb (K i) e := by
        rw [← map_pow, hN, map_mul]
      rw [inv_pow, h2]
      have he0 : algebraMap g.Eb (K i) e ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h2
        exact pow_ne_zero N hϖ h2
      field_simp
    rw [h1]
    exact R.mul_mem (algebraMap_mem_subalgebra_of_valuation_le_one g R e he) (R.pow_mem hinv' N)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
