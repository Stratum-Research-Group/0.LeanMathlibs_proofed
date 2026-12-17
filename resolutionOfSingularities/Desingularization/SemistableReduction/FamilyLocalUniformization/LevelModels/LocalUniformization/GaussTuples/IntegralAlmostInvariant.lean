import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.TransportedSeriesDatum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InvariantRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParams
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOverCenterLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace IntegralAlmostInvariant
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem norm_eq_of_norm_sub_lt_norm {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have h1 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  have h2 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  rw [norm_sub_rev] at h2
  rcases le_total ‖y - x‖ ‖x‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    rcases le_total ‖y - x‖ ‖y‖ with h4 | h4
    · rw [max_eq_right h4] at h2
      exact le_antisymm h1 h2
    · rw [max_eq_left h4] at h2
      exact absurd (h2.trans_lt h) (lt_irrefl _)
  · exact absurd (h3.trans_lt h) (lt_irrefl _)

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (h : ‖y - x‖ < 1) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  have h1 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  exact h1.trans (max_le h.le hx)

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₃) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - ((b : K) : Ω)‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.extendedMaximalIdeal (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₄) X.e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₄)) σ) := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_fourthScale_mul_letterVar_div_le_one Y)
    · have h0 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  rw [Y.Q_eq b f hf]
  have h1 := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint] using h1

def IsIntegralAlmostInvariant (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (x : Ω) : Prop := ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (f : Ω) = x ∧ ‖x‖ ≤ 1 ∧ ‖Y.Q f - x‖ < 1

theorem isIntegralAlmostInvariant_add (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) {x y : Ω} (hx : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y x) (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y y) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y (x + y) := by
  obtain ⟨f, rfl, hf1, hfq⟩ := hx
  obtain ⟨g, rfl, hg1, hgq⟩ := hy
  refine ⟨f + g, by simp, ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf1 hg1)
  · rw [map_add, show Y.Q f + Y.Q g - ((f : Ω) + g) = (Y.Q f - f) + (Y.Q g - g) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hfq hgq)

theorem isIntegralAlmostInvariant_mul (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) {x y : Ω} (hx : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y x) (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y y) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y (x * y) := by
  obtain ⟨f, rfl, hf1, hfq⟩ := hx
  obtain ⟨g, rfl, hg1, hgq⟩ := hy
  have hQg : ‖Y.Q g‖ ≤ 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_le_one_of_norm_sub_lt_one hgq hg1
  refine ⟨f * g, by simp, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ hf1 (norm_nonneg _) hg1
  · rw [map_mul, show Y.Q f * Y.Q g - ((f : Ω) * g) = (Y.Q f - f) * Y.Q g + (f : Ω) * (Y.Q g - g) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hfq hQg
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right hf1 (norm_nonneg _) hgq

theorem isIntegralAlmostInvariant_algebraMap (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y (algebraMap k Ω c.1) := by
  refine ⟨algebraMap k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) c.1, rfl, ?_, ?_⟩
  · have h0 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring X.C₁ (X.C₁.R.algebraMap_mem c)
    exact_mod_cast h0
  · rw [AlgHom.commutes, sub_self, norm_zero]
    exact one_pos

theorem var_mem_adjoinParams (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] :=
  (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem isIntegralAlmostInvariant_var (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y Y.u := by
  refine ⟨⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.var_mem_adjoinParams Y⟩, rfl, ?_, ?_⟩
  · have h := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1
    have h2 : ‖Y.u‖₊ ≤ 1 := h ▸ Y.ru_lt.le
    exact_mod_cast h2
  · rw [Y.Q_u _ rfl, sub_self, norm_zero]
    exact one_pos

theorem isIntegralAlmostInvariant_of_mem_thirdChart [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) {x : Ω} (hx : x ∈ X.C₃.R) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y x := by
  have hK : x ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₃ hx
  refine ⟨⟨x, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hK⟩, rfl, ?_, ?_⟩
  · have h0 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring X.C₃ hx
    exact_mod_cast h0
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_embedding_sub_lt_one Y ⟨⟨x, hK⟩, hx⟩ _ rfl

theorem isIntegralAlmostInvariant_div (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) {x y : Ω} (hx : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y x) (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y y) (hy1 : ‖y‖ = 1) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y (x / y) := by
  obtain ⟨f, rfl, hf1, hfq⟩ := hx
  obtain ⟨g, rfl, -, hgq⟩ := hy
  have hg0 : (g : Ω) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hy1
    exact zero_ne_one hy1
  have hQg : ‖Y.Q g‖ = 1 := by
    rw [← hy1]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_eq_of_norm_sub_lt_norm (by rw [hy1]; exact hgq)
  have hQg0 : Y.Q g ≠ 0 := by
    intro h
    rw [h, norm_zero] at hQg
    exact zero_ne_one hQg
  refine ⟨f / g, by simp, ?_, ?_⟩
  · rw [norm_div, hy1, div_one]
    exact hf1
  · rw [map_div₀, div_sub_div _ _ hQg0 hg0, norm_div, norm_mul, hQg, hy1, mul_one, div_one,
      show Y.Q f * (g : Ω) - Y.Q g * f = (Y.Q f - f) * g - (f : Ω) * (Y.Q g - g) by ring]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hy1, mul_one]
      exact hfq
    · rw [norm_neg, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right hf1 (norm_nonneg _) hgq

def integralAlmostInvariantSubalgebra (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω where
  carrier := {x | IsIntegralAlmostInvariant Y x}
  mul_mem' := fun hx hy => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_mul Y hx hy
  add_mem' := fun hx hy => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_add Y hx hy
  algebraMap_mem' := fun c => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_algebraMap Y c

theorem isIntegralAlmostInvariant_of_mem_localizationAtCenter [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R) {x : Ω}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u]))) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y x := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have hle : A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u]) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.integralAlmostInvariantSubalgebra Y := by
    refine sup_le (fun z hz => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_of_mem_thirdChart Y (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X (hSg hz))) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_var Y
  have h1' : ‖h‖₊ = 1 := h1
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_div Y (hle hg) (hle hh) (by rw [← coe_nnnorm, h1', NNReal.coe_one])

theorem norm_embedding_eq_of_isMonomial [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (hf : X.C₂.IsMonomial (f : Ω)) :
    ‖Y.Q f‖ = ‖(f : Ω)‖ := by
  obtain ⟨γ, -, e, he, he1, c, hfe⟩ := hf
  have he3 : e ∈ X.C₃.R := (X.h₃ true).le.1.1 he
  have heK : e ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₂ he
  have hxK : ∀ i, X.C₂.x i ∈ K := fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₂ (X.C₂.x_mem i).1
  let E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨e, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) heK⟩
  let Xi : Fin X.C₂.r → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := fun i => ⟨X.C₂.x i, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (hxK i)⟩
  have hcoe : ((algebraMap k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) γ * E * ∏ i, Xi i ^ c i : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) : Ω) =
      algebraMap k Ω γ * e * ∏ i, X.C₂.x i ^ c i := by
    have h := map_mul (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).val (algebraMap k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) γ * E) (∏ i, Xi i ^ c i)
    rw [map_prod, map_mul] at h
    simp only [map_zpow₀] at h
    exact h
  have hF : f = algebraMap k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) γ * E * ∏ i, Xi i ^ c i := Subtype.ext (hfe.trans hcoe.symm)
  have he1' : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := he1
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hQE : ‖Y.Q E‖ = ‖e‖ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_eq_of_norm_sub_lt_norm (by rw [he1']; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_embedding_sub_lt_one Y ⟨⟨e, heK⟩, he3⟩ E rfl)
  have hQX : ∀ i, ‖Y.Q (Xi i)‖ = ‖X.C₂.x i‖ := fun i =>
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨⟨X.C₂.x i, hxK i⟩, (X.h₃ true).le.1.1 (X.C₂.x_mem i).1⟩
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_isRefinedBy (X.h₃ true).le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_boundaryCoord X.C₂ i)) (Xi i) rfl
  have : ‖Y.Q f‖ = ‖algebraMap k Ω γ * e * ∏ i, X.C₂.x i ^ c i‖ := by
    rw [hF, map_mul, map_mul, map_prod, AlgHom.commutes, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_prod, norm_prod, hQE]
    simp_rw [map_zpow₀, norm_zpow, hQX]
  rw [this, ← hfe]

end IntegralAlmostInvariant
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
