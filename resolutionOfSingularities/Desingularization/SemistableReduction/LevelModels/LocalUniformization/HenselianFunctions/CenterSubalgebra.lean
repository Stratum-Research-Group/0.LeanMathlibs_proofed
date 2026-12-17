import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LawPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_inj]; simp

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_le_coe]; simp

theorem le_centerSubalgebra (X : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : X ≤ localizationAtCenterSubalgebra (normValuation Ω) X := fun x hx =>
  ⟨x, hx, 1, one_mem _, by simp, by simp⟩

theorem centerSubalgebra_mono {X Y : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : X ≤ Y) : localizationAtCenterSubalgebra (normValuation Ω) X ≤ localizationAtCenterSubalgebra (normValuation Ω) Y := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩; exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem centerSubalgebra_centerSubalgebra_le (X : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : localizationAtCenterSubalgebra (normValuation Ω) (localizationAtCenterSubalgebra (normValuation Ω) X) ≤ localizationAtCenterSubalgebra (normValuation Ω) X := by
  rintro _ ⟨_, ⟨g1, hg1, h1, hh1, e1, rfl⟩, _, ⟨g2, hg2, h2, hh2, e2, rfl⟩, e, rfl⟩
  have : normValuation Ω g2 = 1 := by rw [map_div₀, e2, div_one] at e; exact e
  exact ⟨g1 * h2, mul_mem hg1 hh2, h1 * g2, mul_mem hh1 hg2, by rw [map_mul, e1, this, one_mul],
    by rw [div_div_div_eq]⟩

theorem centerSubalgebra_eq_of_le_of_le {X Y : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h1 : X ≤ Y) (h2 : Y ≤ localizationAtCenterSubalgebra (normValuation Ω) X) : localizationAtCenterSubalgebra (normValuation Ω) Y = localizationAtCenterSubalgebra (normValuation Ω) X :=
  le_antisymm ((centerSubalgebra_mono h2).trans (centerSubalgebra_centerSubalgebra_le X)) (centerSubalgebra_mono h1)

theorem inv_mem_centerSubalgebra {X : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {h : Ω} (hh : h ∈ X) (h1 : normValuation Ω h = 1) : h⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) X :=
  ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩

theorem norm_le_one_of_mem_centerSubalgebra {X : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hX : ∀ x ∈ X, ‖x‖ ≤ 1) {y : Ω} (hy : y ∈ localizationAtCenterSubalgebra (normValuation Ω) X) : ‖y‖ ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hy; rw [norm_div, normValuation_eq_one_iff.1 h1, div_one]; exact hX g hg

theorem mem_centerSubalgebra_iff (X : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (y : Ω) : y ∈ localizationAtCenterSubalgebra (normValuation Ω) X ↔ y ∈ localizationAtCenter (normValuation Ω) X := Iff.rfl

def unitBall : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  algebraMap_mem' := fun r => normValuation_le_one_iff.1 r.2

def fractionField (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : IntermediateField k Ω where
  carrier := {x | ∃ g ∈ B, ∃ h ∈ B, x = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, rfl⟩ ⟨g', hg', h', hh', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, rfl⟩ ⟨g', hg', h', hh', rfl⟩
    by_cases h0 : h = 0
    · exact ⟨g', hg', h', hh', by simp [h0]⟩
    by_cases h0' : h' = 0
    · exact ⟨g, hg, h, hh, by simp [h0']⟩
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by rw [div_add_div _ _ h0 h0']⟩
  algebraMap_mem' c := by
    by_cases hc : normValuation Ω (algebraMap k Ω c) ≤ 1
    · exact ⟨algebraMap k Ω c, B.algebraMap_mem (⟨c, hc⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)), 1, one_mem _, by simp⟩
    · have hc' : normValuation Ω (algebraMap k Ω c⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
      exact ⟨1, one_mem _, algebraMap k Ω c⁻¹, B.algebraMap_mem (⟨c⁻¹, hc'⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)), by simp⟩
  inv_mem' := by
    rintro _ ⟨g, hg, h, hh, rfl⟩
    exact ⟨h, hh, g, hg, by rw [inv_div]⟩

theorem localizationAtCenter_subset_fractionField (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : localizationAtCenter (normValuation Ω) B ⊆ fractionField B := by
  rintro _ ⟨g, hg, h, hh, _, rfl⟩; exact ⟨g, hg, h, hh, rfl⟩

theorem isAffineModel_of_fg {K : IntermediateField k Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hfg : B.FG) (hle : ∀ x ∈ B, ‖x‖ ≤ 1)
    (hBK : (B : Set Ω) ⊆ K) (hK : K ≤ fractionField B) : IsAffineModel (normValuation Ω) K B :=
  ⟨hfg, fun f hf => normValuation_le_one_iff.2 (hle f hf), fun f => ⟨fun h => hK h, by
    rintro ⟨g, hg, h, hh, rfl⟩; exact div_mem (hBK hg) (hBK hh)⟩⟩

theorem isSeparable_mono {F F' : IntermediateField k Ω} (h : F ≤ F') {x : Ω} (hx : IsSeparable F x) : IsSeparable F' x := by
  let i : F →+* F' := (IntermediateField.inclusion h).toRingHom
  have hq : ((minpoly F x).map i).Separable := Polynomial.Separable.map (show (minpoly F x).Separable from hx)
  have h0 : Polynomial.aeval x ((minpoly F x).map i) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap F' Ω).comp i = algebraMap F Ω := by ext; rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  exact hq.of_dvd (minpoly.dvd _ _ h0)

theorem isSeparable_of_mem {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) : IsSeparable F x := by
  have := isSeparable_algebraMap (F := F) (K := Ω) ⟨x, hx⟩
  exact this

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
