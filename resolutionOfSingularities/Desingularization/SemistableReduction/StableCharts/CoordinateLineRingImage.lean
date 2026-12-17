import Desingularization.SemistableReduction.StableCharts.TransportedSeriesMap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace FieldRangeTransport
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LawPowerSeries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

def axisRing (A : FormalFlow L) : Subalgebra k L := A.Sg.comap L.val

def axisRingImage (A : FormalFlow L) : Subalgebra k Ω := (axisRing A).map Q

theorem inv_mem_localSubalgebra (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) (h1 : ‖x‖ = 1) : x⁻¹ ∈ A.Sg := by
  obtain ⟨B, _, hS⟩ := A.Sg_aff
  have hx' : x ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx'
  have hg1 : normValuation Ω g = 1 := by
    have hx1 : ‖g / h‖ = 1 := h1
    rw [norm_div, normValuation_eq_one_iff.1 hh1, div_one] at hx1
    exact normValuation_eq_one_iff.2 hx1
  have hmem : (g / h)⁻¹ ∈ localizationSetAtCenter (normValuation Ω) B := ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩
  rw [← hS] at hmem
  exact hmem

theorem norm_apply_eq_one_of_mem_localSubalgebra (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {h : L} (hS : (h : Ω) ∈ A.Sg)
    (h1 : ‖(h : Ω)‖ = 1) : ‖Q h‖ = 1 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hi : ((h⁻¹ : L) : Ω) ∈ A.Sg := by simpa using inv_mem_localSubalgebra A hS h1
  have a1 := hQ h hS
  have a2 := hQ h⁻¹ hi
  rw [map_inv₀, norm_inv] at a2
  have hpos : 0 < ‖Q h‖ := norm_pos_iff.2 (by simpa using hh0)
  have a3 : 1 ≤ ‖Q h‖ := by rwa [inv_le_one₀ hpos] at a2
  linarith

theorem centerSubalgebra_map_eq_centerSubalgebra_axisRingImage (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (BL : Subalgebra k L)
    (hB : (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) (BL.map L.val)) : localizationAtCenterSubalgebra (normValuation Ω) (BL.map Q) = localizationAtCenterSubalgebra (normValuation Ω) (axisRingImage Q A) := by
  have hBS : BL ≤ axisRing A := fun x hx => by
    show (x : Ω) ∈ A.Sg
    have hm : (x : Ω) ∈ localizationSetAtCenter (normValuation Ω) (BL.map L.val) := le_centerSubalgebra _ ⟨x, hx, rfl⟩
    rw [← hB] at hm
    exact hm
  refine (centerSubalgebra_eq_of_le_of_le_centerSubalgebra (Subalgebra.map_mono hBS) ?_).symm
  rintro _ ⟨s, hs, rfl⟩
  have hs' : (s : Ω) ∈ localizationSetAtCenter (normValuation Ω) (BL.map L.val) := by rw [← hB]; exact hs
  obtain ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, h1, hsd⟩ := hs'
  have hsgh : s = g / h := Subtype.ext (by simpa using hsd)
  have hQh : ‖Q h‖ = 1 := norm_apply_eq_one_of_mem_localSubalgebra Q A hQ (hBS hh) (normValuation_eq_one_iff.1 h1)
  exact ⟨Q g, ⟨g, hg, rfl⟩, Q h, ⟨h, hh, rfl⟩, normValuation_eq_one_iff.2 hQh, by rw [hsgh, map_div₀]; rfl⟩

theorem map_comap_val {B : Subalgebra k Ω} (hB : ∀ x ∈ B, x ∈ L) : (B.comap L.val).map L.val = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hB x hx⟩, hx, rfl⟩

theorem isAffineModel_map_comap (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {B : Subalgebra k Ω}
    (hB : IsAffineModel (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B) :
    IsAffineModel (normValuation Ω) Q.fieldRange ((B.comap L.val).map Q) := by
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  have hBSg : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have hm : x ∈ localizationSetAtCenter (normValuation Ω) B := le_centerSubalgebra B hx
    rw [← hS] at hm
    exact hm
  refine isAffineModel_of_fg ?_ ?_ ?_ ?_
  · refine Subalgebra.FG.map _ (Subalgebra.fg_of_fg_map _ L.val Subtype.val_injective ?_)
    rw [map_comap_val hBL]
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

theorem coe_centerSubalgebra_axisRingImage (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {B : Subalgebra k Ω}
    (hB : IsAffineModel (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B) :
    ((localizationAtCenterSubalgebra (normValuation Ω) (axisRingImage Q A) : Subalgebra k Ω) : Set Ω) = localizationSetAtCenter (normValuation Ω) ((B.comap L.val).map Q) := by
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  rw [← centerSubalgebra_map_eq_centerSubalgebra_axisRingImage Q A hQ (B.comap L.val) (by rw [map_comap_val hBL]; exact hS)]
  rfl

theorem powerSeriesCoeff_mem_centerSubalgebra_axisRingImage (A : FormalFlow L) (y : Q.fieldRange) (hy : (y : Ω) ∈ axisRingImage Q A) (e : ℕ) :
    powerSeriesCoeff (transportedSeriesMap Q A.τ) e y ∈ localizationAtCenterSubalgebra (normValuation Ω) (axisRingImage Q A) := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hye : y = equivFieldRange Q s := Subtype.ext hsy.symm
  rw [hye, powerSeriesCoeff_transportedSeriesMap]
  exact le_centerSubalgebra _ ⟨_, A.Sg_co s e hs, rfl⟩

theorem axisRingImage_subset_fieldRange (A : FormalFlow L) : (axisRingImage Q A : Set Ω) ⊆ Q.fieldRange := by
  rintro _ ⟨y, _, rfl⟩
  exact ⟨y, rfl⟩

end FieldRangeTransport
end Desingularization.SemistableReduction.FormalFlows
