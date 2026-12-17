import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShiftedPointStrictBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Filter Topology Set
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]

def IsGoodShiftDisc (C : ValuationChart (ValuationAtlases.normValuation Ω) K) (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (j : Fin C.c) (s : ℝ) : Prop :=
  ∀ b : Ω, ‖b‖ ≤ s → ∀ g : C.R, (g : Ω) ≠ 0 → ‖shiftedPoint C hS j b g - g‖ < ‖(g : Ω)‖

variable {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial Ω}

theorem IsGoodShiftDisc.mono {hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)} {s s' : ℝ} (h : IsGoodShiftDisc C hS j s') (hs : s ≤ s') :
    IsGoodShiftDisc C hS j s := fun b hb => h b (hb.trans hs)

theorem isGoodShiftDisc_expNegEps_sq_div_two (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (hNearPointExtendsToField : ValuationCharts.NearPointExtendsToField k Ω (ValuationAtlases.normValuation Ω))
    (hMonomialLocalUniformization : HasMonomialLocalUniformization (ValuationAtlases.normValuation Ω) K) (heps0 : 0 < (C.expNegEps : ℝ)) (heps1 : (C.expNegEps : ℝ) ≤ 1) :
    IsGoodShiftDisc C hS j ((C.expNegEps : ℝ) ^ 2 / 2) := by
  set s₀ : ℝ := (C.expNegEps : ℝ) ^ 2 / 2 with hs₀
  have hs₀0 : 0 ≤ s₀ := by positivity
  have hs₀e : s₀ < C.expNegEps := by nlinarith
  have hs₀1 : s₀ < 1 := lt_of_lt_of_le hs₀e heps1
  intro b hb g hg
  have hb1 : ‖b‖ < 1 := hb.trans_lt hs₀1
  set δ : ℝ≥0 := ⟨s₀, hs₀0⟩
  have hNear : ValuationCharts.IsNear (ValuationAtlases.normValuation Ω) C C.R.val (shiftedPoint C hS j b) δ := by
    refine ⟨fun f => normValuation_lt_one_iff.2 (norm_shiftedPoint_sub_lt_one hb1 f), fun i f n hf hn => ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    change ‖shiftedPoint C hS j b f - (f : Ω)‖ ≤ s₀ * ‖(n : Ω)‖
    rw [(isShiftedPoint_shiftedPoint hb1).1 i f hf, hf, hn, shiftedCoord, add_sub_cancel_left]
    split_ifs with hi
    · subst hi
      change ‖b‖ ≤ s₀ * ‖(1 : Ω)‖
      rw [norm_one, mul_one]; exact hb
    · rw [norm_zero]; exact mul_nonneg hs₀0 (norm_nonneg _)
  obtain ⟨Q', hQ'1, hQ'2⟩ := hNearPointExtendsToField K hMonomialLocalUniformization C Ω (ValuationAtlases.normValuation Ω) K.val C.R.val (shiftedPoint C hS j b) δ (fun f => rfl)
    (fun f g h => h) hNear
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_pow]; change s₀ < _; nlinarith)
  have := NNReal.coe_le_coe.2 (hQ'2 ⟨g, mem_field_of_mem_ring C g.2⟩)
  push_cast at this
  change ‖Q' ⟨g, mem_field_of_mem_ring C g.2⟩ - g‖ * C.expNegEps ≤ s₀ * ‖(g : Ω)‖ at this
  rw [hQ'1 g _ rfl] at this
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.2 hg
  by_contra h; push Not at h
  nlinarith

theorem lt_norm_interiorCoord_of_isGoodShiftDisc (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (hy0 : C.y j ≠ 0) {s : ℝ}
    (h : IsGoodShiftDisc C hS j s) : s < ‖C.y j‖ := by
  by_contra hle; push Not at hle
  have hy1 : ‖C.y j‖ < 1 := normValuation_lt_one_iff.1 (C.y_mem j).2
  have hb : ‖-C.y j‖ < 1 := by rwa [norm_neg]
  have := h (-C.y j) (by rw [norm_neg]; exact hle) ⟨C.y j, (C.y_mem j).1⟩ hy0
  have e := shiftedPoint_coord (hS := hS) (j := j) hb (Sum.inr (Sum.inl j))
  have e2 : (⟨C.y j, (C.y_mem j).1⟩ : C.R) = ⟨C.coord (Sum.inr (Sum.inl j)), coord_mem_ring C _⟩ := rfl
  rw [e2, e, shiftedCoord, if_pos rfl] at this
  change ‖C.y j + -C.y j - C.y j‖ < ‖C.y j‖ at this
  rw [add_neg_cancel, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]
  {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial Ω}

theorem exists_isGoodShiftDisc_not_forall_norm_shiftedPoint_sub_le (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) (hy0 : C.y j ≠ 0) (hEF : ValuationCharts.ExpNegEpsBoundedMonotoneTendsToOne k Ω (ValuationAtlases.normValuation Ω))
    (hNearPointExtendsToField : ValuationCharts.NearPointExtendsToField k Ω (ValuationAtlases.normValuation Ω)) (hSTD : ValuationCharts.ChartHasStandardPresentation k Ω (ValuationAtlases.normValuation Ω))
    (hMonomialLocalUniformization : HasMonomialLocalUniformization (ValuationAtlases.normValuation Ω) K) (hFull : IsFull (ValuationAtlases.normValuation Ω) K)
    (hgauss : ∀ s : ℝ, 0 < s → s < 1 → ∃ u, IsGaussPointOneVar K u s)
    (hV : PowerNormOneUpToMonomial C) (hRs : ResidueAlgebraicOverResidueCoords C) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ IsGoodShiftDisc C hS j r ∧ ∀ u, IsGaussPointOneVar K u r → ∀ θ₀ : ℝ, θ₀ < 1 →
      ¬ ∀ n : C.R, ‖shiftedPoint C hS j u n - n‖ ≤ θ₀ * ‖(n : Ω)‖ := by
  obtain ⟨heps1, -, heps0, -⟩ := hEF K hMonomialLocalUniformization C
  have heps0' : 0 < (C.expNegEps : ℝ) := by exact_mod_cast heps0 hFull
  have heps1' : (C.expNegEps : ℝ) ≤ 1 := by exact_mod_cast heps1
  set s₀ : ℝ := (C.expNegEps : ℝ) ^ 2 / 2
  have hs₀ : 0 < s₀ := by positivity
  have hg₀ : IsGoodShiftDisc C hS j s₀ := isGoodShiftDisc_expNegEps_sq_div_two hS hNearPointExtendsToField hMonomialLocalUniformization heps0' heps1'
  set S : Set ℝ := {s | 0 ≤ s ∧ IsGoodShiftDisc C hS j s}
  have hbdd : BddAbove S := ⟨‖C.y j‖, fun s hs => (lt_norm_interiorCoord_of_isGoodShiftDisc hS hy0 hs.2).le⟩
  have hne : s₀ ∈ S := ⟨hs₀.le, hg₀⟩
  set r := sSup S with hrdef
  have hr0 : s₀ ≤ r := le_csSup hbdd hne
  have hrpos : 0 < r := lt_of_lt_of_le hs₀ hr0
  have hry : r ≤ ‖C.y j‖ := csSup_le ⟨s₀, hne⟩ fun s hs => (lt_norm_interiorCoord_of_isGoodShiftDisc hS hy0 hs.2).le
  have hr1 : r < 1 := lt_of_le_of_lt hry (normValuation_lt_one_iff.1 (C.y_mem j).2)
  have hbelow : ∀ s, 0 < s → s < r → IsGoodShiftDisc C hS j s := fun s _ hs => by
    obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup ⟨s₀, hne⟩ hs
    exact hs'.2.mono hss'.le
  have hgauss' : ∀ s, 0 < s → s < r → ∃ u, IsGaussPointOneVar K u s := fun s hs hsr => hgauss s hs (hsr.trans hr1)
  obtain ⟨u, hu⟩ := hgauss r hrpos hr1
  have hle : ∀ g : C.R, ‖shiftedPoint C hS j u g - g‖ ≤ ‖(g : Ω)‖ := fun g =>
    norm_shiftedPoint_sub_le_of_forall_lt_radius hS hstd hrpos hr1 hgauss' g (norm_nonneg _) (fun s hs0 hsr b hb => by
      by_cases hg : (g : Ω) = 0
      · have : g = 0 := Subtype.ext hg
        rw [this]; simp
      · exact (hbelow s hs0 hsr b hb g hg).le) hu.1.le
  have hgood : IsGoodShiftDisc C hS j r := fun b hb g hg =>
    (norm_shiftedPoint_sub_le_of_isGaussPointOneVar hS hstd hrpos.le hr1 hu g hb).trans_lt
      (norm_shiftedPoint_sub_lt_norm hS hstd hV hRs hrpos hr1 hu hle g hg)
  refine ⟨r, hrpos, hr1, hgood, fun u' hu' θ₀ hθ₀ hnear => ?_⟩
  obtain ⟨s₁, hs₁, hs₁1, hg₁⟩ := exists_gt_norm_shiftedPoint_sub_lt_norm hS hstd hEF hNearPointExtendsToField hSTD hMonomialLocalUniformization hFull hgauss
    hrpos.le hr1 hu' hθ₀ hnear
  have : s₁ ≤ r := le_csSup hbdd ⟨hrpos.le.trans hs₁.le, hg₁⟩
  linarith

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
