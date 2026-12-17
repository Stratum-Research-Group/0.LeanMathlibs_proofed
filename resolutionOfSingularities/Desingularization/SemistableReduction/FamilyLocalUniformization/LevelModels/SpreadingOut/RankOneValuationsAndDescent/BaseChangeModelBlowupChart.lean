import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SmallConstantSpan
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizedBlowupOverModel
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartIntegerSpan
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirectedCriterion
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraNormal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}

def IsRadicalUniformizerSpan (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField) : Prop :=
  ∀ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, ∀ (y : L.formField) (m : ℕ), y ∈ S' → y ^ m ∈ Desingularization.LogRegularModels.spanIn S' {L.formUniformizer} → 0 < m →
    y ∈ Desingularization.LogRegularModels.spanIn S' {L.formUniformizer}

namespace BlowupChartData
variable (d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍) {t : L.formField}

theorem formUniformizer_mem_modelChart : L.formUniformizer ∈ d.A' :=
  (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).mem_local.2 fun S hS => s.pin S (d.hX' hS)

theorem exists_formUniformizer_pow_mem_span (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) : ∃ n : ℕ, L.formUniformizer ^ n ∈ Desingularization.LogRegularModels.spanIn d.A' d.T := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hac := hB.away_chart d.hA' d.formUniformizer_mem_modelChart (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L)
  have h1 : (1 : L.formField) ∈ Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.BirationalAlgebra.away d.A' L.formUniformizer) d.T := by
    refine hB.span_local.2 fun R hR => ?_
    rw [hac.2] at hR
    rw [← d.gen' R hR.1]
    exact hD.2 R (d.hX' hR.1) hR.2
  obtain ⟨n, hn⟩ := (hB.span_away d.formUniformizer_mem_modelChart (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L)).1 h1
  exact ⟨n, by rwa [mul_one] at hn⟩

theorem exists_formUniformizer_pow_eq_mul (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (ht0 : t ≠ 0) : ∃ n : ℕ, ∃ c ∈ d.modelBlowupChart t, L.formUniformizer ^ n = t * c := by
  obtain ⟨n, hn⟩ := d.exists_formUniformizer_pow_mem_span hD
  refine ⟨n, L.formUniformizer ^ n * t⁻¹, Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.mul_mem_of_mem_spanIn (d.modelChart_le_modelBlowupChart t) (fun x hx => ?_) hn, by field_simp⟩
  rw [← div_eq_mul_inv]
  exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.div_mem_normalizedBlowupChart _ _ hx

theorem memSpanSmallConstant_of_pow (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) (b : K) (m : ℕ) (hb : b ∈ d.baseChangeModelBlowupChart t) (hm : 0 < m)
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant (d.baseChangeModelBlowupChart t) (b ^ m)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant (d.baseChangeModelBlowupChart t) b := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  obtain ⟨-, hch, hmod⟩ := d.baseChangeModelBlowupChart_fg_isChartDefinedOver t
  obtain ⟨s0, hs0, n, c, u, hc, hu, e⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra (d.modelBlowupChart t) hb
  have hs0C : L.incl s0 ∈ d.baseChangeModelBlowupChart t := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L hs0
  have hr1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant (d.baseChangeModelBlowupChart t) (∑ i, algebraMap g.Eb K (c i) * L.incl (u i)) :=
    Finset.sum_induction _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant (d.baseChangeModelBlowupChart t)) (fun _ _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.add) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.zero _)
      fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.algebraMap_mul (hc i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L (hu i))
  have hr2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant (d.baseChangeModelBlowupChart t) (b - L.incl s0) := by rw [e, add_sub_cancel_left]; exact hr1
  have h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant (d.baseChangeModelBlowupChart t) (L.incl s0 ^ m) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.pow_of_pow_of_sub hb hs0C hr2 m h
  obtain ⟨N, hN, h3⟩ := h2.exists_pow_mem_span L.ne
  have hI : Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) {L.formUniformizer}) = Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) {L.formUniformizer} :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_spanIn_eq _
  have hff := Desingularization.SemistableReduction.LevelSubrings.comapSet_spanImage_eq_of_isChartDefinedOver Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm L (d.baseChangeModelBlowupChart t) hch _ hI
  have h4 : s0 ^ (m * N) ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) {L.formUniformizer} := by
    rw [← hff]
    show L.incl (s0 ^ (m * N)) ∈ L.spanImage (d.baseChangeModelBlowupChart t) _
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanImage_spanIn, Set.image_singleton, L.embedding_formUniformizer_eq_uniformizer, map_pow, pow_mul]
    exact h3
  have h5 : s0 ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) {L.formUniformizer} := by
    refine hB.span_local.2 fun S' hS' => ?_
    obtain ⟨q, hq, rfl⟩ := hS'
    have hLocMemSpec : Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) q ∈ Desingularization.LogRegularModels.spec (d.modelBlowupChart t) := hmod.localizationAt_mem_spec hq
    have hle : L.comapSubalgebra (d.baseChangeModelBlowupChart t) ≤ Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) q := fun x hx => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem q hx
    exact hr _ (d.mem_normalizedBlowup_and_modelChart_le_iff.2 ⟨t, ht, ht0, hLocMemSpec⟩).1 s0 (m * N) (hle hs0C) (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_mono hle h4) (Nat.mul_pos hm hN)
  obtain ⟨a, ha, ea⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_spanIn_singleton_iff.1 h5
  have h6 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant (d.baseChangeModelBlowupChart t) (L.incl s0) :=
    ⟨L.ϖ, L.lt, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.2 ⟨L.incl a, ha, by rw [ea, map_mul, L.embedding_formUniformizer_eq_uniformizer]⟩⟩
  have : b = L.incl s0 + (b - L.incl s0) := by ring
  rw [this]
  exact h6.add hr2

theorem exists_uniformizer_pow_mul_mem_of_isIntegral (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) (x : K) (hx : IsIntegral (d.baseChangeModelBlowupChart t) x) :
    ∃ n : ℕ, algebraMap g.Eb K (g.π ^ n) * x ∈ d.baseChangeModelBlowupChart t := by
  have oB := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g
  have hϖA : L.incl L.formUniformizer ∈ d.A := d.modelChart_le_comapSubalgebra_chart d.formUniformizer_mem_modelChart
  have hϖ0 : L.incl L.formUniformizer ≠ 0 := (map_ne_zero L.incl).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L)
  have hc1 := (oB.away_chart d.hA hϖA hϖ0).1
  have hle1 : d.A ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.formUniformizer) := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have htA : L.incl t ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.formUniformizer) := hle1 (d.modelChart_le_comapSubalgebra_chart (d.sub ht))
  have ht0' : L.incl t ≠ 0 := (map_ne_zero L.incl).2 ht0
  have hc2 := (oB.away_chart hc1 htA ht0').1
  set W := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.formUniformizer)) (L.incl t) with hW
  have hle2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away d.A (L.incl L.formUniformizer) ≤ W := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have htinv : (L.incl t)⁻¹ ∈ W := Algebra.subset_adjoin (Or.inr rfl)
  have hCW : d.baseChangeModelBlowupChart t ≤ W := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L fun b hb => hc2.2.2 _ ?_
    have h1 : IsIntegral (Algebra.adjoin kk ((d.A' : Set L.formField) ∪ (fun f => f / t) '' d.T)) b := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_of_mem_adjoin_integral _ hb
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_embedding_of_forall_embedding_mem L ?_ h1
    have : Algebra.adjoin kk ((d.A' : Set L.formField) ∪ (fun f => f / t) '' d.T) ≤ L.comapSubalgebra W := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hle2 (hle1 (d.modelChart_le_comapSubalgebra_chart hy))
      · show L.incl (f / t) ∈ W
        rw [map_div₀, div_eq_mul_inv]
        exact mul_mem (hle2 (hle1 (d.modelChart_le_comapSubalgebra_chart (d.sub hf)))) htinv
    exact fun e he => this he
  have hxW : x ∈ W := hc2.2.2 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_of_le hCW hx)
  obtain ⟨m, hm⟩ := (oB.mem_away htA ht0').1 hxW
  obtain ⟨n, hn⟩ := (oB.mem_away hϖA hϖ0).1 hm
  obtain ⟨N, c0, hc0, e0⟩ := d.exists_formUniformizer_pow_eq_mul hD ht0
  obtain ⟨y, -, hy1, hπ⟩ := L.unif g.π (L.le g.π_mem) g.π_lt
  refine ⟨n + N * m, ?_⟩
  have e1 : L.incl L.formUniformizer ^ N = L.incl t * L.incl c0 := by rw [← map_pow, e0, map_mul]
  have : algebraMap g.Eb K (g.π ^ (n + N * m)) * x =
      algebraMap g.Eb K (y ^ (n + N * m)) * (L.incl c0 ^ m * (L.incl L.formUniformizer ^ n * (L.incl t ^ m * x))) := by
    rw [hπ, mul_pow, map_mul, map_pow (algebraMap g.Eb K) L.ϖ, ← L.embedding_formUniformizer_eq_uniformizer, pow_add, pow_mul, e1]
    ring
  rw [this]
  exact mul_mem (Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one _ (by rw [map_pow]; exact pow_le_one' hy1 _))
    (mul_mem (_root_.pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L hc0) _) (d.chart_le_baseChangeModelBlowupChart t hn))

theorem isNormal_baseChangeModelBlowupChart (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal (d.baseChangeModelBlowupChart t) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.integrallyClosedOfReducedFiber_of_formsDirected Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K L (d.baseChangeModelBlowupChart t) (d.baseChangeModelBlowupChart_fg_isChartDefinedOver t).1 (fun b m hb hm h => d.memSpanSmallConstant_of_pow hr ht ht0 b m hb hm h)
    (d.exists_uniformizer_pow_mul_mem_of_isIntegral hD ht ht0)

theorem baseChangeModelBlowupChart_eq_blowupChart (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) : d.baseChangeModelBlowupChart t = d.blowupChart t :=
  le_antisymm (d.baseChangeModelBlowupChart_le_blowupChart t) (d.blowupChart_le_of_isNormal t (d.isNormal_baseChangeModelBlowupChart hD hr ht ht0))

theorem isAffineChart_baseChangeModelBlowupChart (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (d.baseChangeModelBlowupChart t) :=
  ⟨(d.baseChangeModelBlowupChart_fg_isChartDefinedOver t).1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isFractionSubalgebra_mono (d.chart_le_baseChangeModelBlowupChart t) d.hA.2.1, d.isNormal_baseChangeModelBlowupChart hD hr ht ht0⟩

end BlowupChartData
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
