import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ChartDenominators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.CartierPowers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.cartier_of_power_cartier : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.CartierOfPowerCartier.{u} := by
  intro V W I P r hr hIP ν hP w
  obtain ⟨V0, hV0⟩ : ∃ V0 : V.affineOpens, ν.base w ∈ V0.1 := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ν.base w)) isOpen_univ
    exact ⟨⟨U, hU⟩, hx⟩
  obtain ⟨U1, f, hwU1, hf, hU1⟩ := hP w
  obtain ⟨V1, hwV1, hV1le⟩ : ∃ V1 : W.affineOpens, w ∈ V1.1 ∧ V1.1 ≤ ν ⁻¹ᵁ V0.1 := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, hsub⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (show w ∈ ((ν ⁻¹ᵁ V0.1 : W.Opens) : Set W) from hV0) (ν ⁻¹ᵁ V0.1).isOpen
    exact ⟨⟨U, hU⟩, hx, hsub⟩
  obtain ⟨a, ha1, ha2⟩ := U1.2.exists_basicOpen_le (⟨w, hwV1⟩ : V1.1) hwU1
  let U2 : W.affineOpens := W.affineBasicOpen a
  have hU2le : U2.1 ≤ ν ⁻¹ᵁ V0.1 := ha1.trans hV1le
  let g : Γ(W, U2.1) := (W.presheaf.map (homOfLE (W.basicOpen_le a)).op).hom f
  have hPU2 : (P.comap ν).ideal U2 = Ideal.span {g} := by
    rw [← (P.comap ν).map_ideal_basicOpen U1 a, hU1, Ideal.map_span, Set.image_singleton]
    rfl
  have hgnz : g ∈ nonZeroDivisors Γ(W, U2.1) := by
    have := U1.2.isLocalization_basicOpen a
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers a) Γ(W, W.basicOpen a) hf
  have hJr : ((I.comap ν).ideal U2) ^ r = Ideal.span {g} := by
    rw [← hPU2, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I ν V0 U2 hU2le,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE P ν V0 U2 hU2le, ← Ideal.map_pow, hIP]
  have htop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.span_chartDenominators_eq_top ((I.comap ν).ideal U2) r hr g hgnz hJr
  obtain ⟨c, hc, hwc⟩ : ∃ c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.chartDenominators ((I.comap ν).ideal U2) r g, w ∈ W.basicOpen c := by
    by_contra hno
    push Not at hno
    have hz : w ∈ W.zeroLocus (U := U2.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.chartDenominators ((I.comap ν).ideal U2) r g) := by
      rw [Scheme.mem_zeroLocus_iff]; exact hno
    rw [← Scheme.zeroLocus_span, htop, Scheme.mem_zeroLocus_iff] at hz
    exact hz 1 Submodule.mem_top (by rw [Scheme.basicOpen_one]; exact ha2)
  obtain ⟨a', ha', b', hb', hab'⟩ := hc
  have := U2.2.isLocalization_basicOpen c
  have hgS := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers c) Γ(W, W.basicOpen c) hgnz
  obtain ⟨hmap, hnz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.map_eq_span_of_chartDenominators (S := Γ(W, W.basicOpen c)) ((I.comap ν).ideal U2) r g c a' b' hgnz hJr
    hr ha' hb' hab' hgS
  refine ⟨W.affineBasicOpen c, _, hwc, hnz, ?_⟩
  rw [← (I.comap ν).map_ideal_basicOpen U2 c]
  exact hmap

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.CartierPowers
