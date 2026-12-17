import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.AdjoinParameters
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientsInLastVariables
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.RefinedBaseRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L)

theorem exists_monomial_denominator_laurentMonomial (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) {ι : Type} [Fintype ι] (u g h : ι → Ω)
    (hg : ∀ o, g o ∈ A₀) (hh : ∀ o, h o ∈ A₀) (hgM : ∀ o, C.IsMonomial (g o)) (hhM : ∀ o, C.IsMonomial (h o))
    (hug : ∀ o, u o * h o = g o) (hu : ∀ o, u o ≠ 0) (c : ι → ℤ) :
    ∃ b ∈ A₀, C.IsMonomial b ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial u c * b ∈ A₀ := by
  classical
  let F : ι → Ω := fun o => if 0 ≤ c o then h o ^ (c o).toNat else g o ^ (-c o).toNat
  let G : ι → Ω := fun o => if 0 ≤ c o then g o ^ (c o).toNat else h o ^ (-c o).toNat
  have hFG : ∀ o, u o ^ c o * F o = G o := fun o => by
    simp only [F, G]
    split_ifs with hc
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc
      rw [hn, Int.toNat_natCast, zpow_natCast, ← mul_pow, hug]
    · push Not at hc
      obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hc.le
      rw [hn, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, ← hug, mul_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (hu o)), one_mul]
  refine ⟨∏ o, F o, prod_mem fun o _ => ?_, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.IsMonomial.prod _ fun o _ => ?_, ?_⟩
  · simp only [F]; split_ifs
    · exact pow_mem (hh o) _
    · exact pow_mem (hg o) _
  · simp only [F]; split_ifs
    · exact (hhM o).pow _
    · exact (hgM o).pow _
  · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, ← Finset.prod_mul_distrib]
    simp only [hFG]
    refine prod_mem fun o _ => ?_
    simp only [G]; split_ifs
    · exact pow_mem (hg o) _
    · exact pow_mem (hh o) _

theorem exists_monomial_denominator_const_mul_laurentMonomial (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) {ι : Type} [Fintype ι] (u g h : ι → Ω)
    (hg : ∀ o, g o ∈ A₀) (hh : ∀ o, h o ∈ A₀) (hgM : ∀ o, C.IsMonomial (g o)) (hhM : ∀ o, C.IsMonomial (h o))
    (hug : ∀ o, u o * h o = g o) (hu : ∀ o, u o ≠ 0) {γ : k} (hγ : γ ≠ 0) (c : ι → ℤ) :
    ∃ b ∈ A₀, C.IsMonomial b ∧ algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial u c * b ∈ A₀ := by
  obtain ⟨b, hb, hbM, hmb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomial_denominator_laurentMonomial C A₀ u g h hg hh hgM hhM hug hu c
  by_cases h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ) ≤ 1
  · exact ⟨b, hb, hbM, by
      rw [mul_assoc]; exact mul_mem (A₀.algebraMap_mem (⟨γ, h1⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) hmb⟩
  · have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h1).le
    refine ⟨algebraMap k Ω γ⁻¹ * b, mul_mem (A₀.algebraMap_mem (⟨γ⁻¹, h2⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) hb,
      (C.isMonomial_algebraMap (inv_ne_zero hγ)).mul hbM, ?_⟩
    have h0 : algebraMap k Ω γ ≠ 0 := (_root_.map_ne_zero _).2 hγ
    have e : algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial u c * (algebraMap k Ω γ⁻¹ * b) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial u c * b := by
      rw [map_inv₀]; field_simp
    rw [e]; exact hmb

theorem exists_monomial_denominator_of_mem_adjoin (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (s : Set Ω) (hs : ∀ z ∈ s, ∃ b ∈ A₀, C.IsMonomial b ∧ z * b ∈ A₀) :
    ∀ f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) s, ∃ b ∈ A₀, C.IsMonomial b ∧ f * b ∈ A₀ := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap r => exact ⟨1, one_mem _, C.isMonomial_one, by rw [mul_one]; exact A₀.algebraMap_mem r⟩
  | add f f' _ _ ih ih' =>
    obtain ⟨b, hb, hbM, hfb⟩ := ih
    obtain ⟨b', hb', hbM', hfb'⟩ := ih'
    refine ⟨b * b', mul_mem hb hb', hbM.mul hbM', ?_⟩
    have : (f + f') * (b * b') = (f * b) * b' + (f' * b') * b := by ring
    rw [this]; exact add_mem (mul_mem hfb hb') (mul_mem hfb' hb)
  | mul f f' _ _ ih ih' =>
    obtain ⟨b, hb, hbM, hfb⟩ := ih
    obtain ⟨b', hb', hbM', hfb'⟩ := ih'
    refine ⟨b * b', mul_mem hb hb', hbM.mul hbM', ?_⟩
    have : (f * f') * (b * b') = (f * b) * (f' * b') := by ring
    rw [this]; exact mul_mem hfb hfb'

theorem hasMonomialDenominatorsOver_of_localizationAtCenter (A₀ A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hR : (C.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A') (hA₀ : A₀ ≤ C.R)
    (hden : ∀ f ∈ A', ∃ b ∈ A₀, C.IsMonomial b ∧ f * b ∈ A₀) : C.HasMonomialDenominatorsOver A₀ := by
  refine ⟨hA₀, fun f hf => ?_⟩
  have hf' : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A' := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  obtain ⟨bg, hbg, hbgM, hgb⟩ := hden g hg
  obtain ⟨bh, hbh, hbhM, hhb⟩ := hden h hh
  have hhR : h ∈ C.R := by
    have : h ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A' := ⟨h, hh, 1, one_mem _, by simp, by simp⟩
    rw [← hR] at this; exact this
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  refine ⟨(h * bh) * bg, mul_mem hhb hbg, ((C.isMonomial_of_valuation_eq_one hhR h1).mul hbhM).mul hbgM, ?_⟩
  have : g / h * (h * bh * bg) = (g * bg) * bh := by field_simp
  rw [this]; exact mul_mem hgb hbh

theorem isAffineModel_of_fg (A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hFG : A'.FG) (hR : (C.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A') :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L A' := by
  have hle : ∀ f ∈ A', f ∈ C.R := fun f hf => by
    have : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A' := ⟨f, hf, 1, one_mem _, by simp, by simp⟩
    rw [← hR] at this; exact this
  refine ⟨hFG, fun f hf => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.normValuation_le_one_iff.2 (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.norm_le_one_of_mem_ring C (hle f hf)),
    fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨B, hB, hBR⟩ := C.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
    have hc : ∀ z ∈ B, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A' := fun z hz => by
      rw [← hR, hBR]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
    obtain ⟨g1, hg1, g2, hg2, hg21, rfl⟩ := hc g hg
    obtain ⟨h1, hh1, h2, hh2, hh21, rfl⟩ := hc h hh
    have hg20 : g2 ≠ 0 := by rintro rfl; simp at hg21
    have hh20 : h2 ≠ 0 := by rintro rfl; simp at hh21
    by_cases hh10 : h1 = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp [hh10]⟩
    · exact ⟨g1 * h2, mul_mem hg1 hh2, g2 * h1, mul_mem hg2 hh1, by field_simp⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (C.mem_field_of_mem_ring (hle g hg)) (C.mem_field_of_mem_ring (hle h hh))

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
