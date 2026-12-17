import Desingularization.SemistableReduction.GoodModels.GoodModelOfScheme
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupFunctionField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EventuallyFormModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.DiscreteValuationRingInteger

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem nonUnits_sub : NonunitsFormSubmodule.{u} := by
  intro k _ vk K _ _ W hW R hR
  obtain ⟨⟨s, -, -, -, hWeq⟩, -⟩ := hW
  rw [hWeq] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, p, hp, rfl⟩ := hR
  refine ⟨{ carrier := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
            add_mem' := fun ha hb => RestrictedLocalization.add_mem_nonunitsIn_localizationAt hp ha hb
            zero_mem' := FormSpace.zero_mem_nonunitsIn _
            smul_mem' := fun c x hx => ?_ }, rfl⟩
  show (c : K) * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
  exact FormSpace.mul_mem_nonunitsIn _ c.2 hx

theorem vertical_descent : UniformizerNonunitOfVertical.{u} := by
  intro kk _ g K _ _ L R hV
  obtain ⟨hπR, hπU⟩ := hV
  rw [FormSpace.mem_nonunitsIn_restrictSubalgebra_iff]
  have hpi : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := L.compat L.subfieldUniformizer
  rw [hpi]
  refine ⟨R.algebraMap_mem (⟨L.ϖ, L.lt.le⟩ : g.vE.integer), fun hu => hπU ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, g.vE L.ϖ ^ n < g.vE g.π :=
    exists_pow_lt_of_lt_one ((Valuation.pos_iff _).mpr g.π_ne) L.lt
  have hc : g.vE (L.ϖ ^ n / g.π) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hn.le zero_le
  have hcR : algebraMap g.Eb K (L.ϖ ^ n / g.π) ∈ R :=
    R.algebraMap_mem (⟨L.ϖ ^ n / g.π, hc⟩ : g.vE.integer)
  have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).mpr g.π_ne
  have hϖ0 : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).mpr L.ne
  refine ⟨hπR, hπ0, ?_⟩
  have heq : (algebraMap g.Eb K g.π)⁻¹ =
      algebraMap g.Eb K (L.ϖ ^ n / g.π) * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ n := by
    rw [map_div₀, map_pow, inv_pow]
    field_simp
  rw [heq]
  exact R.mul_mem hcR (R.pow_mem hu.2.2 n)

theorem horizontal_normalizedBlowup : HorizontalPointsOfNormalizedBlowupMem.{u} := by
  intro kk _ g K _ _ X J hV hJ hc
  exact mem_of_mem_normalizedBlowup_of_not_isVertical X J hV hJ hc

theorem extension_of_variety : ExistsFormCoveringVariety.{u} := by
  intro kk _ _ _ g _ K _ _ X hF hV
  obtain ⟨L₀, hL₀⟩ := eventuallyLarge_nonempty_formModel X hV (fieldFormExists kk g K (essFiniteType_of_isFunctionField hF))
  obtain ⟨s⟩ := hL₀ L₀ le_rfl
  exact ⟨L₀, s.cov⟩

theorem extension_ring : DiscreteSubfieldIntegersResidueCharZero.{u} := by
  intro kk _ _ _ g _ L
  have : IsDiscreteValuationRing L.valuation.integer := (isDiscreteValuationRingIntegerOfDiscrete L.E L.valuation rfl).1
  refine ⟨L.valuation.integer, inferInstance, inferInstance, inferInstance, RingEquiv.refl _, ?_⟩
  let ψ : L.valuation.integer →+* g.vE.integer :=
    (L.E.subtype.comp L.valuation.integer.subtype).codRestrict g.vE.integer fun x => x.2
  let φ : L.valuation.integer →+* kk := g.ρ.comp ψ
  have hker : ∀ x ∈ IsLocalRing.maximalIdeal L.valuation.integer, φ x = 0 := by
    intro x hx
    have hnu : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hx
    have hlt : L.valuation (x : L.E) < 1 := lt_of_le_of_ne x.2 fun h =>
      hnu (((Valuation.integer.integers L.valuation).isUnit_iff_valuation_eq_one).mpr h)
    exact (g.ρ_ker (ψ x)).mpr hlt
  let χ : IsLocalRing.ResidueField L.valuation.integer →+* kk :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal L.valuation.integer) φ hker
  exact χ.charZero

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
