import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ArchimedeanRestriction
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ArchimedeanSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationPowerDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneValuationSubring
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RestrictedSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationRingExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.VerticalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Noetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationAtForms.LevelPropertiesDiscrete
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isArchimedeanSubalgebra_dominates_of_isVertical_of_form (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (L : FunctionFieldForm g K) {A : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : IsChartDefinedOverForm L A) {p : Ideal A} (hp : p.IsPrime) (hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    {O : Subalgebra g.vE.integer K} (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    (Ss : Finset L.FormField) (hSs : ∀ z ∈ Ss, L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O) :
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ Ss, L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
  classical
  haveI := hp
  have hD : Desingularization.SemistableReduction.RankOneValuations.RankOneValuations.ExistsRankOneValuationRingDominating L.valuation L.FormField := Desingularization.SemistableReduction.RankOneValuations.RankOneValuations.existsRankOneValuationRingDominating_of_normalizationFinite (fun A hA => (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver).isNoetherianRing_of_fg A hA)
    (normalizationFiniteAtForm kk g K L hRF) (localizationHeightLeOneIsRankOne_atAllLevels kk g g.E₀ L.toDiscreteSubfieldOver) (principalIdealTheoremAtPoint_atAllLevels kk g g.E₀ L.toDiscreteSubfieldOver)
  have hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    ⟨L.restrictSubalgebra A, isAffineChart_restrictSubalgebra L A hA hch, p.comap (L.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, restrictSubalgebra_localizationAt_eq L hch hp⟩
  have hpisR : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := LevelIdeal.uniformizerForm_mem_nonunitsIn_of_isVertical L hV
  have hne : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ≠ ⊤ := by
    intro h
    rw [h] at hpisR
    exact hpisR.2 ⟨Algebra.mem_top, LevelIdeal.uniformizerForm_ne_zero L, Algebra.mem_top⟩
  have hOs : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra (L.restrictSubalgebra O) := fun x => (hO (L.incl x)).imp id (fun h => by
    show L.incl x⁻¹ ∈ O
    rwa [map_inv₀])
  have hdomS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra O) (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    ⟨fun x hx => hdom.1 hx, fun x hx => (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem L O x).2 (hdom.2 ((mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem L _ x).1 hx))⟩
  obtain ⟨O', hV', hR1, hdom', hS'⟩ := hD hPt hne hOs hdomS (S := (Ss : Set L.FormField)) Ss.finite_toSet
    (fun z hz => (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem L O z).2 (hSs z hz))
  obtain ⟨W, hWV, hWdn, hWc, hWdom⟩ := valuationRingExtendsFromForm kk g K L O' hV' (hdom'.2 hpisR)
  have hPtL : IsPointDefinedOverForm L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (formOfVerticalLocalization_of_split_of_linearIndep integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L A p hp hch hV).1
  have hWR := hWdom _ hdom'
  rw [← hPtL] at hWR
  have harch : IsArchimedeanSubalgebra O' := by
    intro x hx y
    have hxi : x⁻¹ ∈ O' := (hV' x).resolve_left hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O'.zero_mem)
    obtain ⟨n, hn⟩ := RankOneValuation.exists_pow_mul_mem O' hV' hR1.2.2 hxi (inv_ne_zero hx0) (by rwa [inv_inv]) y
    refine ⟨n, ?_⟩
    rwa [div_eq_mul_inv, ← inv_pow, mul_comm]
  refine ⟨W, hWV, ?_, isArchimedeanSubalgebra_of_restrictSubalgebra L W hWV (by rw [hWdn]; exact harch), hWR, ?_⟩
  · intro htop
    exact (hWc g.π g.π_lt).2 ⟨htop ▸ Algebra.mem_top, (map_ne_zero _).2 g.π_ne, htop ▸ Algebra.mem_top⟩
  · intro z hz
    rw [← mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem, hWdn]
    exact hS' (Finset.mem_coe.2 hz)
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
