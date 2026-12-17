import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SmallElements
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BlowupChartData
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ChartSpanIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirectedCriterion
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationNonunits
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.PropertiesAtAllLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

theorem normalizedBlowupProperties_valuation {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} [CharZero g.Eb] {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties L.valuation :=
  normalizedBlowupProperties (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver) (normalizationFinite_discreteSubfieldOver kk g g.E₀ L.toDiscreteSubfieldOver) (fun n => DiscreteSubfield.exists_valuation_eq_one_pairwise_sub L.toDiscreteSubfieldOver n)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

def PiSpanIsRadical (s : FormModel L X) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop :=
  ∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍, ∀ (y : L.FormField) (m : ℕ), y ∈ S' → y ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' {L.uniformizerForm} → 0 < m →
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' {L.uniformizerForm}

namespace BlowupChartData
variable (d : BlowupChartData s J 𝔍) {t : L.FormField}

theorem uniformizerForm_mem_restrictSubalgebra_chart : L.uniformizerForm ∈ L.restrictSubalgebra d.A := by
  show L.incl L.uniformizerForm ∈ d.A
  rw [L.inclusion_uniformizerForm]
  exact algebraMap_valuedField_mem_subalgebra_of_valuation_le_one _ L.lt.le

theorem exists_uniformizerForm_pow_mem_span_generators (hD : IsIdealForm s J 𝔍) : ∃ n : ℕ, L.uniformizerForm ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra d.A) d.T := by
  have hB := specLocalization_discreteSubfield L
  have hac := hB.away_chart d.hA' d.uniformizerForm_mem_restrictSubalgebra_chart (LevelIdeal.uniformizerForm_ne_zero L)
  have h1 : (1 : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (L.restrictSubalgebra d.A) L.uniformizerForm) d.T := by
    refine hB.span_local.2 fun R hR => ?_
    rw [hac.2] at hR
    rw [← d.gen' R hR.1]
    exact hD.2 R (d.hX' hR.1) hR.2
  obtain ⟨n, hn⟩ := (hB.span_away d.uniformizerForm_mem_restrictSubalgebra_chart (LevelIdeal.uniformizerForm_ne_zero L)).1 h1
  exact ⟨n, by rwa [mul_one] at hn⟩

theorem exists_uniformizerForm_pow_eq_mul (hD : IsIdealForm s J 𝔍) (ht0 : t ≠ 0) : ∃ n : ℕ, ∃ c ∈ d.levelBlowupChart t, L.uniformizerForm ^ n = t * c := by
  obtain ⟨n, hn⟩ := d.exists_uniformizerForm_pow_mem_span_generators hD
  refine ⟨n, L.uniformizerForm ^ n * t⁻¹, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mul_mem_of_mem_span (d.restrictSubalgebra_chart_le_levelBlowupChart t) (fun x hx => ?_) hn, by field_simp⟩
  rw [← div_eq_mul_inv]
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.div_mem_normalizedBlowupChart _ _ hx

theorem isSmall_of_isSmall_pow (hr : PiSpanIsRadical s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) (b : K) (m : ℕ) (hb : b ∈ d.baseChangeBlowupChart t) (hm : 0 < m)
    (h : IsSmall (d.baseChangeBlowupChart t) (b ^ m)) : IsSmall (d.baseChangeBlowupChart t) b := by
  have hB := specLocalization_discreteSubfield L
  have hch := d.isChartDefinedOverForm_baseChangeBlowupChart t
  obtain ⟨s0, hs0, n, c, u, hc, hu, e⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra (d.levelBlowupChart t) hb
  have hs0C : L.incl s0 ∈ d.baseChangeBlowupChart t := inclusion_mem_baseChangeSubalgebra L hs0
  have hr1 : IsSmall (d.baseChangeBlowupChart t) (∑ i, algebraMap g.Eb K (c i) * L.incl (u i)) :=
    Finset.sum_induction _ (IsSmall (d.baseChangeBlowupChart t)) (fun _ _ => IsSmall.add) (IsSmall.zero _)
      fun i _ => IsSmall.algebraMap_mul_of_valuation_lt_one (hc i) (inclusion_mem_baseChangeSubalgebra L (hu i))
  have hr2 : IsSmall (d.baseChangeBlowupChart t) (b - L.incl s0) := by
    rw [e, add_sub_cancel_left]
    exact hr1
  have h2 : IsSmall (d.baseChangeBlowupChart t) (L.incl s0 ^ m) := IsSmall.pow_of_isSmall_sub hb hs0C hr2 m h
  obtain ⟨N, hN, h3⟩ := h2.exists_pow_mem_span L.ne
  have hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (d.baseChangeBlowupChart t)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (d.baseChangeBlowupChart t)) {L.uniformizerForm}) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (d.baseChangeBlowupChart t)) {L.uniformizerForm} :=
    LevelIdeal.span_span _
  have hff := restrictSet_extendIdeal_eq_of_isChartDefinedOverForm integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField L (d.baseChangeBlowupChart t) hch _ hI
  have h4 : s0 ^ (m * N) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (d.baseChangeBlowupChart t)) {L.uniformizerForm} := by
    rw [← hff]
    show L.incl (s0 ^ (m * N)) ∈ L.extendIdeal (d.baseChangeBlowupChart t) _
    rw [LevelIdeal.extendIdeal_span, Set.image_singleton, L.inclusion_uniformizerForm, map_pow, pow_mul]
    exact h3
  have h5 : s0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (d.baseChangeBlowupChart t)) {L.uniformizerForm} := by
    refine hB.span_local.2 fun S' hS' => ?_
    obtain ⟨q, hq, rfl⟩ := hS'
    have hLocalizationMemSpec : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra (d.baseChangeBlowupChart t)) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.levelBlowupChart t) := by
      rw [← d.restrictSubalgebra_baseChangeBlowupChart t]
      exact ⟨q, hq, rfl⟩
    have hle : L.restrictSubalgebra (d.baseChangeBlowupChart t) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra (d.baseChangeBlowupChart t)) q := fun x hx => mem_localizationAt_of_mem q hx
    exact hr _ (d.mem_normalizedBlowup_and_restrict_le_iff.2 ⟨t, ht, ht0, hLocalizationMemSpec⟩).1 s0 (m * N) (hle hs0C) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.span_mono hle h4) (Nat.mul_pos hm hN)
  obtain ⟨a, ha, ea⟩ := mem_span_singleton_iff_of_valuation.1 h5
  have h6 : IsSmall (d.baseChangeBlowupChart t) (L.incl s0) :=
    ⟨L.ϖ, L.lt, mem_span_singleton_iff.2 ⟨L.incl a, ha, by rw [ea, map_mul, L.inclusion_uniformizerForm]⟩⟩
  have : b = L.incl s0 + (b - L.incl s0) := by ring
  rw [this]
  exact h6.add hr2

theorem exists_uniformizer_pow_mul_mem_of_isIntegral (hD : IsIdealForm s J 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) (x : K) (hx : IsIntegral (d.baseChangeBlowupChart t) x) :
    ∃ n : ℕ, algebraMap g.Eb K (g.π ^ n) * x ∈ d.baseChangeBlowupChart t := by
  have oB := specLocalization_rankOneBase g
  have hϖA : L.incl L.uniformizerForm ∈ d.A := d.uniformizerForm_mem_restrictSubalgebra_chart
  have hϖ0 : L.incl L.uniformizerForm ≠ 0 := (map_ne_zero L.incl).2 (LevelIdeal.uniformizerForm_ne_zero L)
  have hc1 := (oB.away_chart d.hA hϖA hϖ0).1
  have hle1 : d.A ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.uniformizerForm) := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have htA : L.incl t ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.uniformizerForm) := hle1 (d.sub ht)
  have ht0' : L.incl t ≠ 0 := (map_ne_zero L.incl).2 ht0
  have hc2 := (oB.away_chart hc1 htA ht0').1
  set W := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.uniformizerForm)) (L.incl t) with hW
  have hle2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.uniformizerForm) ≤ W := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have htinv : (L.incl t)⁻¹ ∈ W := Algebra.subset_adjoin (Or.inr rfl)
  have hCW : d.baseChangeBlowupChart t ≤ W := by
    refine baseChangeSubalgebra_le L fun b hb => hc2.2.2 _ ?_
    have h1 : IsIntegral (Algebra.adjoin L.valuation.integer ((L.restrictSubalgebra d.A : Set L.FormField) ∪ (fun f => f / t) '' d.T)) b :=
      isIntegral_of_mem_adjoin_isIntegral _ hb
    refine isIntegral_inclusion_of_forall_mem L ?_ h1
    have : Algebra.adjoin L.valuation.integer ((L.restrictSubalgebra d.A : Set L.FormField) ∪ (fun f => f / t) '' d.T) ≤ L.restrictSubalgebra W := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hle2 (hle1 hy)
      · show L.incl (f / t) ∈ W
        rw [map_div₀, div_eq_mul_inv]
        exact mul_mem (hle2 (hle1 (d.sub hf))) htinv
    exact fun e he => this he
  have hxW : x ∈ W := hc2.2.2 _ (isIntegral_mono hCW hx)
  obtain ⟨m, hm⟩ := (oB.mem_away htA ht0').1 hxW
  obtain ⟨n, hn⟩ := (oB.mem_away hϖA hϖ0).1 hm
  obtain ⟨N, c0, hc0, e0⟩ := d.exists_uniformizerForm_pow_eq_mul hD ht0
  obtain ⟨y, -, hy1, hπ⟩ := L.unif g.π (L.le g.uniformizer_mem_discreteSubfield) g.π_lt
  refine ⟨n + N * m, ?_⟩
  have e1 : L.incl L.uniformizerForm ^ N = L.incl t * L.incl c0 := by rw [← map_pow, e0, map_mul]
  have : algebraMap g.Eb K (g.π ^ (n + N * m)) * x =
      algebraMap g.Eb K (y ^ (n + N * m)) * (L.incl c0 ^ m * (L.incl L.uniformizerForm ^ n * (L.incl t ^ m * x))) := by
    rw [hπ, mul_pow, map_mul, map_pow (algebraMap g.Eb K) L.ϖ, ← L.inclusion_uniformizerForm, pow_add, pow_mul, e1]
    ring
  rw [this]
  exact mul_mem (algebraMap_valuedField_mem_subalgebra_of_valuation_le_one _ (by rw [map_pow]; exact pow_le_one' hy1 _))
    (mul_mem (_root_.pow_mem (inclusion_mem_baseChangeSubalgebra L hc0) _) (d.chart_le_baseChangeBlowupChart t hn))

end BlowupChartData
end

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} [CharZero g.Eb] {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

namespace BlowupChartData
variable (d : BlowupChartData s J 𝔍) {t : L.FormField}

theorem isAffineChart_levelBlowupChart (t : L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (d.levelBlowupChart t) := ((normalizedBlowupProperties_valuation L).blc_chart d.hA' d.fin).1

theorem fg_baseChangeBlowupChart (t : L.FormField) : (d.baseChangeBlowupChart t).FG := by
  obtain ⟨σ, hσ⟩ := (d.isAffineChart_levelBlowupChart t).1
  classical
  refine ⟨σ.image L.incl, ?_⟩
  show Algebra.adjoin g.vE.integer ((σ.image L.incl : Finset K) : Set K) = L.baseChangeSubalgebra (d.levelBlowupChart t)
  rw [← hσ, baseChangeSubalgebra_adjoin_eq_adjoin_image_inclusion, Finset.coe_image]

theorem isNormal_baseChangeBlowupChart (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal (d.baseChangeBlowupChart t) :=
  integrallyClosedOfReducedFiber_of_fieldFormsDirected fieldFormsDirected kk g K L (d.baseChangeBlowupChart t) (d.fg_baseChangeBlowupChart t) (fun b m hb hm h => d.isSmall_of_isSmall_pow hr ht ht0 b m hb hm h)
    (d.exists_uniformizer_pow_mul_mem_of_isIntegral hD ht ht0)

theorem baseChangeBlowupChart_eq_blowupChart (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) : d.baseChangeBlowupChart t = d.blowupChart t :=
  le_antisymm (d.baseChangeBlowupChart_le_blowupChart t) (d.blowupChart_le_baseChangeBlowupChart_of_isNormal t (d.isNormal_baseChangeBlowupChart hD hr ht ht0))

theorem isAffineChart_baseChangeBlowupChart (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (d.baseChangeBlowupChart t) :=
  ⟨d.fg_baseChangeBlowupChart t, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isFractionSubalgebra_mono (d.chart_le_baseChangeBlowupChart t) d.hA.2.1, d.isNormal_baseChangeBlowupChart hD hr ht ht0⟩

end BlowupChartData
end
end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
