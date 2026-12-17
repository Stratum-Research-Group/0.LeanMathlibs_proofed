import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartFractionBasicOpens
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverData
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

section

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover {X : Scheme.{u}} {R : Type u} [CommRing R] (ρ : X ⟶ Spec (CommRingCat.of R))
    {ι : Type u} (s : Finset ι) (g : ι → R) (d : ℕ) (J : Ideal R) (O : ι → X.Opens) : Prop where
  degree_pos : 0 < d
  span_pow_le : Ideal.span (g '' (s : Set ι)) ^ d ≤ J
  isIntegralOverIdeal_of_mem : ∀ x ∈ J, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (Ideal.span (g '' (s : Set ι)) ^ d) x
  isAffineOpen : ∀ a ∈ s, IsAffineOpen (O a)
  exists_mem_open : ∀ x : X, ∃ a ∈ s, x ∈ O a
  generator_mem_nonZeroDivisors : ∀ a ∈ s, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ∈ nonZeroDivisors Γ(X, O a)
  generator_dvd : ∀ a ∈ s, ∀ b ∈ s, ∃ t, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) * t = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g b)
  generator_pow_dvd_of_mem : ∀ a ∈ s, ∀ j ∈ J, ∃ c, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) j
  mem_closure_fractions : ∀ a ∈ s, ∀ c : Γ(X, O a), c ∈ Subring.closure (Set.range (_root_.Desingularization.Blowup.sectionsRingHom ρ (O a)) ∪
    {c' | ∃ j ∈ J, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c' = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) j})
  exists_pow_mul_eq_zero : ∀ a ∈ s, ∀ r : R, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) r = 0 → ∃ m : ℕ, g a ^ m * r = 0
  basicOpen_le_of_mul_eq : ∀ a ∈ s, ∀ b ∈ s, ∀ t : Γ(X, O b), _root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) * t = _root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g a) →
    X.basicOpen t ≤ O a

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.generator_pow_mem (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) : g a ^ d ∈ J :=
  D.span_pow_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_image_of_mem g ha)) d)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.powGenerator (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) : ↥J := ⟨g a ^ d, D.generator_pow_mem ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.ideal_comap_eq_span_pow (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) :
    ((_root_.Desingularization.Blowup.specIdealSheaf J).comap ρ).ideal ⟨O a, D.isAffineOpen a ha⟩ =
      Ideal.span {_root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d} := by
  rw [_root_.Desingularization.Blowup.comap_specIdealSheaf_ideal]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro j hj
    obtain ⟨c, hc⟩ := D.generator_pow_dvd_of_mem a ha j hj
    rw [Ideal.mem_comap]
    exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [mul_comm]; exact hc⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
    exact Ideal.mem_map_of_mem _ (D.generator_pow_mem ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.isLocallyGeneratedByNonZeroDivisor_comap (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) : _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((_root_.Desingularization.Blowup.specIdealSheaf J).comap ρ) := by
  intro x
  obtain ⟨a, ha, hx⟩ := D.exists_mem_open x
  exact ⟨⟨O a, D.isAffineOpen a ha⟩, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d, hx, _root_.pow_mem (D.generator_mem_nonZeroDivisors a ha) d, D.ideal_comap_eq_span_pow ha⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.toAffineBlowup (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) : X ⟶ _root_.Desingularization.Blowup.affineBlowup J :=
  (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).lift ρ D.isLocallyGeneratedByNonZeroDivisor_comap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.toAffineBlowup_comp_toSpec (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) : D.toAffineBlowup ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J = ρ :=
  (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).lift_comp ρ D.isLocallyGeneratedByNonZeroDivisor_comap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.isLocallyGeneratedByNonZeroDivisor_comap_toAffineBlowup (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) :
    _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((_root_.Desingularization.Blowup.specIdealSheaf J).comap (D.toAffineBlowup ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)) := by
  rw [D.toAffineBlowup_comp_toSpec]; exact D.isLocallyGeneratedByNonZeroDivisor_comap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.le_preimage_chart (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) :
    O a ≤ D.toAffineBlowup ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator ha) ''ᵁ ⊤) := by
  intro x hx
  have h := _root_.Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span J D.toAffineBlowup D.isLocallyGeneratedByNonZeroDivisor_comap_toAffineBlowup x (D.powGenerator ha)
    ⟨⟨O a, D.isAffineOpen a ha⟩, hx, by
      rw [D.toAffineBlowup_comp_toSpec, D.ideal_comap_eq_span_pow ha]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.powGenerator, map_pow]⟩
  show D.toAffineBlowup.base x ∈ (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator ha) ''ᵁ ⊤)
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.restrict_basicOpen_mem_nonZeroDivisors {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.preimage_chart_le (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) :
    D.toAffineBlowup ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator ha) ''ᵁ ⊤) ≤ O a := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := D.exists_mem_open x
  have hOb := D.isAffineOpen b hb
  obtain ⟨s, hsle, hxs⟩ := hOb.exists_basicOpen_le ⟨x, hx⟩ hxb
  have hVb : X.basicOpen s ≤ O b := X.basicOpen_le s
  have hVaff : IsAffineOpen (X.basicOpen s) := hOb.basicOpen s
  have e1 := _root_.Desingularization.Blowup.comap_specIdealSheaf_ideal_eq_span J D.toAffineBlowup (D.powGenerator ha) ⟨X.basicOpen s, hVaff⟩ hsle
  rw [D.toAffineBlowup_comp_toSpec] at e1
  have e2 := _root_.Desingularization.Blowup.comap_specIdealSheaf_ideal J ρ ⟨X.basicOpen s, hVaff⟩
  have eres : _root_.Desingularization.Blowup.sectionsRingHom ρ (X.basicOpen s) =
      (X.presheaf.map (homOfLE hVb).op).hom.comp (_root_.Desingularization.Blowup.sectionsRingHom ρ (O b)) :=
    RingHom.ext fun r => _root_.Desingularization.Blowup.sectionsRingHom_restrict ρ hVb r
  have e3 : Ideal.map (_root_.Desingularization.Blowup.sectionsRingHom ρ (O b)) J = Ideal.span {_root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) ^ d} := by
    rw [← _root_.Desingularization.Blowup.comap_specIdealSheaf_ideal J ρ ⟨O b, hOb⟩]; exact D.ideal_comap_eq_span_pow hb
  rw [eres, ← Ideal.map_map, e3, Ideal.map_span, Set.image_singleton] at e2
  rw [e2] at e1
  set res := (X.presheaf.map (homOfLE hVb).op).hom
  obtain ⟨t, ht⟩ := D.generator_dvd b hb a ha
  have hy1 : _root_.Desingularization.Blowup.sectionsRingHom ρ (X.basicOpen s) ((D.powGenerator ha : J) : R) =
      res (_root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g b)) ^ d * res t ^ d := by
    rw [eres]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.powGenerator, RingHom.comp_apply, map_pow]
    rw [← ht, map_mul, mul_pow]
  have hnzd : res (_root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) ^ d) ∈ nonZeroDivisors Γ(X, X.basicOpen s) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.restrict_basicOpen_mem_nonZeroDivisors hOb s (_root_.pow_mem (D.generator_mem_nonZeroDivisors b hb) d) hVb
  have hmem : res (_root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) ^ d) ∈
      Ideal.span {_root_.Desingularization.Blowup.sectionsRingHom ρ (X.basicOpen s) ((D.powGenerator ha : J) : R)} := by
    rw [← e1]; exact Ideal.mem_span_singleton_self _
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hmem
  rw [hy1, map_pow] at hw
  have hunit : IsUnit (res t) := by
    have h0 : res (_root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g b)) ^ d * (w * res t ^ d - 1) = 0 := by
      linear_combination hw
    have h1 : w * res t ^ d - 1 = 0 := by
      rw [← map_pow] at h0
      exact (mem_nonZeroDivisors_iff.mp hnzd).1 _ (by rw [mul_comm]; rw [mul_comm] at h0; exact h0)
    have h2 : res t ^ d * w = 1 := by linear_combination h1
    exact IsUnit.of_mul_eq_one (res t ^ (d - 1) * w) (by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel D.degree_pos]; exact h2)
  have hxt : x ∈ X.basicOpen (res t) := by
    rw [X.basicOpen_of_isUnit hunit]; exact hxs
  have hbo' := D.basicOpen_le_of_mul_eq a ha b hb t ht
  have : X.basicOpen (res t) ≤ X.basicOpen t := by
    rw [Scheme.basicOpen_res]; exact inf_le_right
  exact hbo' (this hxt)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.preimage_chart_eq (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) :
    D.toAffineBlowup ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator ha) ''ᵁ ⊤) = O a :=
  le_antisymm (D.preimage_chart_le ha) (D.le_preimage_chart ha)

end

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverData
