import Desingularization.FunctorialResolution.IntegralClosurePowers.ChartFractions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

structure BlowupChartCriterion {X : Scheme.{u}} {R : Type u} [CommRing R] (ρ : X ⟶ Spec (CommRingCat.of R))
    {ι : Type u} (s : Finset ι) (g : ι → R) (d : ℕ) (J : Ideal R) (O : ι → X.Opens) : Prop where
  exponent_pos : 0 < d
  span_pow_le : Ideal.span (g '' (s : Set ι)) ^ d ≤ J
  integral_of_mem : ∀ x ∈ J, IsIntegralOverIdeal (Ideal.span (g '' (s : Set ι)) ^ d) x
  isAffineOpen_chart : ∀ a ∈ s, IsAffineOpen (O a)
  exists_mem_chart : ∀ x : X, ∃ a ∈ s, x ∈ O a
  generator_mem_nonZeroDivisors : ∀ a ∈ s, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ∈ nonZeroDivisors Γ(X, O a)
  generator_dvd_generator : ∀ a ∈ s, ∀ b ∈ s, ∃ t, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) * t = Desingularization.Blowup.sectionsRingHom ρ (O a) (g b)
  pow_dvd_of_mem : ∀ a ∈ s, ∀ j ∈ J, ∃ c, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c = Desingularization.Blowup.sectionsRingHom ρ (O a) j
  sections_mem_closure : ∀ a ∈ s, ∀ c : Γ(X, O a), c ∈ Subring.closure (Set.range (Desingularization.Blowup.sectionsRingHom ρ (O a)) ∪
    {c' | ∃ j ∈ J, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c' = Desingularization.Blowup.sectionsRingHom ρ (O a) j})
  exists_pow_mul_eq_zero : ∀ a ∈ s, ∀ r : R, Desingularization.Blowup.sectionsRingHom ρ (O a) r = 0 → ∃ m : ℕ, g a ^ m * r = 0
  basicOpen_le_chart : ∀ a ∈ s, ∀ b ∈ s, ∀ t : Γ(X, O b), Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) * t = Desingularization.Blowup.sectionsRingHom ρ (O b) (g a) →
    X.basicOpen t ≤ O a

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

namespace BlowupChartCriterion

theorem pow_mem (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : g a ^ d ∈ J := by
  exact D.span_pow_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_image_of_mem g (Finset.mem_coe.mpr ha))) d)

def chartCenter (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : ↥J := ⟨g a ^ d, D.pow_mem ha⟩

theorem comap_ideal_eq_span_pow (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    ((Desingularization.Blowup.specIdealSheaf J).comap ρ).ideal ⟨O a, D.isAffineOpen_chart a ha⟩ =
      Ideal.span {Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d} := by
  rw [comap_specIdealSheaf_ideal]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro j hj
    obtain ⟨c, hc⟩ := D.pow_dvd_of_mem a ha j hj
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨c, (mul_comm _ _).trans hc⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
    exact Ideal.mem_map_of_mem _ (D.pow_mem ha)

theorem isEffectiveCartier_comap (D : BlowupChartCriterion ρ s g d J O) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf J).comap ρ) := by
  intro x
  obtain ⟨a, ha, hx⟩ := D.exists_mem_chart x
  exact ⟨⟨O a, D.isAffineOpen_chart a ha⟩, _, hx,
    _root_.pow_mem (D.generator_mem_nonZeroDivisors a ha) d, D.comap_ideal_eq_span_pow ha⟩

def toBlowup (D : BlowupChartCriterion ρ s g d J O) : X ⟶ Desingularization.Blowup.affineBlowup J :=
  (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).lift ρ D.isEffectiveCartier_comap

theorem toBlowup_comp_toSpec (D : BlowupChartCriterion ρ s g d J O) : D.toBlowup ≫ Desingularization.Blowup.AffineBlowup.toSpec J = ρ := by
  exact (isBlowupAlongIdealSheaf_affineBlowup_toSpec J).lift_comp ρ D.isEffectiveCartier_comap

theorem isEffectiveCartier_comap_toBlowup (D : BlowupChartCriterion ρ s g d J O) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf J).comap (D.toBlowup ≫ Desingularization.Blowup.AffineBlowup.toSpec J)) := by
  rw [D.toBlowup_comp_toSpec]
  exact D.isEffectiveCartier_comap

theorem le_preimage_chart_image (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    O a ≤ D.toBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤) := by
  intro x hx
  have hmem := mem_opensRange_affineBlowupChart_of_ideal_eq_span J D.toBlowup
    D.isEffectiveCartier_comap_toBlowup x (D.chartCenter ha)
    ⟨⟨O a, D.isAffineOpen_chart a ha⟩, hx, by
      rw [D.toBlowup_comp_toSpec, D.comap_ideal_eq_span_pow ha, ← map_pow]
      rfl⟩
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.image_top_eq_opensRange]
  exact hmem

theorem restrict_basicOpen_mem_nonZeroDivisors {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  haveI := hU.isLocalization_basicOpen r
  exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers r) _ ⟨s, hs, rfl⟩

theorem preimage_chart_image_le (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    D.toBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤) ≤ O a := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := D.exists_mem_chart x
  obtain ⟨t, ht⟩ := D.generator_dvd_generator b hb a ha
  apply D.basicOpen_le_chart a ha b hb t ht
  obtain ⟨r, hrle, hxr⟩ := (D.isAffineOpen_chart b hb).exists_basicOpen_le
    (V := O b ⊓ D.toBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤))
    ⟨x, hxb, hx⟩ hxb
  have hVb : X.basicOpen r ≤ O b := X.basicOpen_le r
  have hVaff : IsAffineOpen (X.basicOpen r) := (D.isAffineOpen_chart b hb).basicOpen r
  have hVc : X.basicOpen r ≤ D.toBlowup ⁻¹ᵁ
      (Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤) :=
    hrle.trans inf_le_right
  have h3 := (comap_specIdealSheaf_ideal J (D.toBlowup ≫ AffineBlowup.toSpec J)
    ⟨X.basicOpen r, hVaff⟩).symm.trans
    (comap_specIdealSheaf_ideal_eq_span J D.toBlowup (D.chartCenter ha) ⟨X.basicOpen r, hVaff⟩ hVc)
  rw [D.toBlowup_comp_toSpec] at h3
  have hgb : sectionsRingHom ρ (X.basicOpen r) (g b ^ d) ∈
      Ideal.map (sectionsRingHom ρ (X.basicOpen r)) J :=
    Ideal.mem_map_of_mem _ (D.pow_mem hb)
  rw [h3, Ideal.mem_span_singleton'] at hgb
  obtain ⟨y, hy⟩ := hgb
  have hy' : y * sectionsRingHom ρ (X.basicOpen r) (g a) ^ d =
      sectionsRingHom ρ (X.basicOpen r) (g b) ^ d := by
    rw [← map_pow, ← map_pow]
    exact hy
  have ht' : sectionsRingHom ρ (X.basicOpen r) (g b) * (X.presheaf.map (homOfLE hVb).op).hom t =
      sectionsRingHom ρ (X.basicOpen r) (g a) := by
    rw [sectionsRingHom_restrict ρ hVb (g b), sectionsRingHom_restrict ρ hVb (g a), ← ht, map_mul]
  have hnzd : sectionsRingHom ρ (X.basicOpen r) (g b) ∈ nonZeroDivisors Γ(X, X.basicOpen r) := by
    rw [sectionsRingHom_restrict ρ hVb (g b)]
    exact restrict_basicOpen_mem_nonZeroDivisors (D.isAffineOpen_chart b hb) r
      (D.generator_mem_nonZeroDivisors b hb) hVb
  have hone : sectionsRingHom ρ (X.basicOpen r) (g b) ^ d *
      ((X.presheaf.map (homOfLE hVb).op).hom t ^ d * y) =
      sectionsRingHom ρ (X.basicOpen r) (g b) ^ d * 1 := by
    calc _ = y * (sectionsRingHom ρ (X.basicOpen r) (g b) *
            (X.presheaf.map (homOfLE hVb).op).hom t) ^ d := by rw [mul_pow]; ring
      _ = y * sectionsRingHom ρ (X.basicOpen r) (g a) ^ d := by rw [ht']
      _ = _ := by rw [hy', mul_one]
  rw [mul_cancel_left_mem_nonZeroDivisors (_root_.pow_mem hnzd d)] at hone
  have hunit : IsUnit ((X.presheaf.map (homOfLE hVb).op).hom t) :=
    (isUnit_pow_iff D.exponent_pos.ne').mp (isUnit_iff_exists_inv.mpr ⟨y, hone⟩)
  have hbo := X.basicOpen_of_isUnit hunit
  rw [Scheme.basicOpen_res] at hbo
  have hxV : x ∈ X.basicOpen r ⊓ X.basicOpen t := by
    rw [hbo]
    exact hxr
  exact hxV.2

theorem preimage_chart_image_eq (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    D.toBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤) = O a := by
  exact le_antisymm (D.preimage_chart_image_le ha) (D.le_preimage_chart_image ha)

end BlowupChartCriterion

end Desingularization.FunctorialResolution.IntegralClosurePowers
