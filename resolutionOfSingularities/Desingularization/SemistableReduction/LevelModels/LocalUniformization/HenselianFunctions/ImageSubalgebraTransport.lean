import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TransportSeriesMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace SeriesTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

def axisSubalgebra (A : FormalFlow L) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) L := A.Sg.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))

def imageSubalgebra (A : FormalFlow L) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := (axisSubalgebra A).map (Q.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))

theorem inv_mem_axisRing (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) (h1 : ‖x‖ = 1) : x⁻¹ ∈ A.Sg := by
  obtain ⟨B, _, hS⟩ := A.Sg_aff
  have hx' : x ∈ localizationAtCenter (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx'
  have hg1 : normValuation Ω g = 1 := by
    have hx1 : ‖g / h‖ = 1 := h1
    rw [norm_div, normValuation_eq_one_iff.1 hh1, div_one] at hx1
    exact normValuation_eq_one_iff.2 hx1
  have hin : (g / h)⁻¹ ∈ localizationAtCenter (normValuation Ω) B := ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩
  rw [← hS] at hin
  exact hin

theorem norm_apply_eq_one_of_mem_axisRing (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {h : L} (hS : (h : Ω) ∈ A.Sg)
    (h1 : ‖(h : Ω)‖ = 1) : ‖Q h‖ = 1 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hi : ((h⁻¹ : L) : Ω) ∈ A.Sg := by simpa using inv_mem_axisRing A hS h1
  have a1 := hQ h hS
  have a2 := hQ h⁻¹ hi
  rw [map_inv₀, norm_inv] at a2
  have hpos : 0 < ‖Q h‖ := norm_pos_iff.2 (by simpa using hh0)
  have hge : 1 ≤ ‖Q h‖ := by rwa [inv_le_one₀ hpos] at a2
  linarith

theorem centerSubalgebra_map_eq_centerSubalgebra_imageSubalgebra (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (BL : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) L)
    (hB : (A.Sg : Set Ω) = localizationAtCenter (normValuation Ω) (BL.map (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))))) :
    localizationAtCenterSubalgebra (normValuation Ω) (BL.map (Q.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) = localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A) := by
  have hBS : BL ≤ axisSubalgebra A := fun x hx => by
    show (x : Ω) ∈ A.Sg
    have hc : (x : Ω) ∈ localizationAtCenter (normValuation Ω) (BL.map (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) :=
      le_centerSubalgebra _ ⟨x, hx, rfl⟩
    rw [← hB] at hc
    exact hc
  refine (centerSubalgebra_eq_of_le_of_le (Subalgebra.map_mono hBS) ?_).symm
  rintro _ ⟨s, hs, rfl⟩
  have hs' : (s : Ω) ∈ localizationAtCenter (normValuation Ω) (BL.map (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) := by
    rw [← hB]; exact hs
  obtain ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, h1, hsd⟩ := hs'
  have hsgh : s = g / h := Subtype.ext (by simpa using hsd)
  have hQh : ‖Q h‖ = 1 := norm_apply_eq_one_of_mem_axisRing Q A hQ (hBS hh) (normValuation_eq_one_iff.1 h1)
  exact ⟨Q g, ⟨g, hg, rfl⟩, Q h, ⟨h, hh, rfl⟩, normValuation_eq_one_iff.2 hQh, by rw [hsgh, map_div₀]; rfl⟩

theorem map_comap_val_eq {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hB : ∀ x ∈ B, x ∈ L) : (B.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) L.val) = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hB x hx⟩, hx, rfl⟩

theorem isAffineModel_map_comap (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (hB : IsAffineModel (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = localizationAtCenter (normValuation Ω) B) :
    IsAffineModel (normValuation Ω) Q.fieldRange ((B.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Q)) := by
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  have hBSg : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have hc : x ∈ localizationAtCenter (normValuation Ω) B := le_centerSubalgebra B hx
    rw [← hS] at hc
    exact hc
  refine isAffineModel_of_fg ?_ ?_ ?_ ?_
  · refine Subalgebra.FG.map _ (Subalgebra.fg_of_fg_map _ (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) Subtype.val_injective ?_)
    rw [map_comap_val_eq hBL]
    exact hB.1
  · rintro _ ⟨y, hy, rfl⟩
    exact hQ y (hBSg _ hy)
  · rintro _ ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg, h, hh, hf⟩ := (hB.2.2 f).1 f.2
    refine ⟨Q ⟨g, hBL g hg⟩, ⟨⟨g, hBL g hg⟩, hg, rfl⟩, Q ⟨h, hBL h hh⟩, ⟨⟨h, hBL h hh⟩, hh, rfl⟩, ?_⟩
    have hfe : f = ⟨g, hBL g hg⟩ / ⟨h, hBL h hh⟩ := Subtype.ext (by rw [hf]; rfl)
    rw [hfe, map_div₀]
    rfl

theorem centerSubalgebra_imageSubalgebra_eq_localizationAtCenter (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (hB : IsAffineModel (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = localizationAtCenter (normValuation Ω) B) :
    ((localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Set Ω) = localizationAtCenter (normValuation Ω) ((B.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Q)) := by
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  rw [← centerSubalgebra_map_eq_centerSubalgebra_imageSubalgebra Q A hQ (B.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) (by rw [map_comap_val_eq hBL]; exact hS)]
  rfl

theorem seriesCoeff_mem_centerSubalgebra_imageSubalgebra (A : FormalFlow L) (y : Q.fieldRange) (hy : (y : Ω) ∈ imageSubalgebra Q A) (e : ℕ) :
    seriesCoeff (transportSeriesMap Q A.τ) e y ∈ localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A) := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hye : y = equivFieldRange Q s := Subtype.ext hsy.symm
  rw [hye, seriesCoeff_transportSeriesMap]
  exact le_centerSubalgebra _ ⟨_, A.Sg_co s e hs, rfl⟩

theorem imageSubalgebra_subset_fieldRange (A : FormalFlow L) : (imageSubalgebra Q A : Set Ω) ⊆ Q.fieldRange := by
  rintro _ ⟨y, _, rfl⟩
  exact ⟨y, rfl⟩

end SeriesTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
