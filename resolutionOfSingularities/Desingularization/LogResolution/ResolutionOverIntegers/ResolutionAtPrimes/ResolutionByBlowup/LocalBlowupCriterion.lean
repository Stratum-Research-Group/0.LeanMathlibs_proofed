import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.AffineBlowupChart
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

structure LocalBlowupCriterion {X : Scheme.{u}} {R : Type u} [CommRing R] (ρ : X ⟶ Spec (CommRingCat.of R))
    {ι : Type u} (s : Finset ι) (g : ι → R) (d : ℕ) (J : Ideal R) (O : ι → X.Opens) : Prop where
  hd : 0 < d
  hKJ : Ideal.span (g '' (s : Set ι)) ^ d ≤ J
  hJ : ∀ x ∈ J, IsIntegralOverIdeal (Ideal.span (g '' (s : Set ι)) ^ d) x
  hO : ∀ a ∈ s, IsAffineOpen (O a)
  hcov : ∀ x : X, ∃ a ∈ s, x ∈ O a
  hα : ∀ a ∈ s, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ∈ nonZeroDivisors Γ(X, O a)
  h6 : ∀ a ∈ s, ∀ b ∈ s, ∃ t, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) * t = Desingularization.Blowup.sectionsRingHom ρ (O a) (g b)
  hc1 : ∀ a ∈ s, ∀ j ∈ J, ∃ c, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c = Desingularization.Blowup.sectionsRingHom ρ (O a) j
  hc2 : ∀ a ∈ s, ∀ c : Γ(X, O a), c ∈ Subring.closure (Set.range (Desingularization.Blowup.sectionsRingHom ρ (O a)) ∪
    {c' | ∃ j ∈ J, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c' = Desingularization.Blowup.sectionsRingHom ρ (O a) j})
  h4 : ∀ a ∈ s, ∀ r : R, Desingularization.Blowup.sectionsRingHom ρ (O a) r = 0 → ∃ m : ℕ, g a ^ m * r = 0
  hbo : ∀ a ∈ s, ∀ b ∈ s, ∀ t : Γ(X, O b), Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) * t = Desingularization.Blowup.sectionsRingHom ρ (O b) (g a) →
    X.basicOpen t ≤ O a

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

namespace LocalBlowupCriterion

theorem pow_mem (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : g a ^ d ∈ J :=
  D.hKJ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_image_of_mem g ha)) d)

def genPow (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : ↥J := ⟨g a ^ d, D.pow_mem ha⟩

theorem ideal_comap_eq_span_pow (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    ((Desingularization.Blowup.specIdealSheaf J).comap ρ).ideal ⟨O a, D.hO a ha⟩ =
      Ideal.span {Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d} := by
  rw [Desingularization.Blowup.comap_specIdealSheaf_ideal]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro j hj
    obtain ⟨c, hc⟩ := D.hc1 a ha j hj
    rw [Ideal.mem_comap]
    exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [mul_comm]; exact hc⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
    exact Ideal.mem_map_of_mem _ (D.pow_mem ha)

theorem isLocallyGeneratedByNonZeroDivisor_comap (D : LocalBlowupCriterion ρ s g d J O) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf J).comap ρ) := by
  intro x
  obtain ⟨a, ha, hx⟩ := D.hcov x
  exact ⟨⟨O a, D.hO a ha⟩, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d, hx, _root_.pow_mem (D.hα a ha) d, D.ideal_comap_eq_span_pow ha⟩

def toAffineBlowup (D : LocalBlowupCriterion ρ s g d J O) : X ⟶ Desingularization.Blowup.affineBlowup J :=
  (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).lift ρ D.isLocallyGeneratedByNonZeroDivisor_comap

theorem toAffineBlowup_comp_toSpec (D : LocalBlowupCriterion ρ s g d J O) : D.toAffineBlowup ≫ Desingularization.Blowup.AffineBlowup.toSpec J = ρ :=
  (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).lift_comp ρ D.isLocallyGeneratedByNonZeroDivisor_comap

theorem isLocallyGeneratedByNonZeroDivisor_comap_toAffineBlowup_comp (D : LocalBlowupCriterion ρ s g d J O) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf J).comap (D.toAffineBlowup ≫ Desingularization.Blowup.AffineBlowup.toSpec J)) := by
  rw [D.toAffineBlowup_comp_toSpec]; exact D.isLocallyGeneratedByNonZeroDivisor_comap

theorem le_preimage_image_affineBlowupChart (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    O a ≤ D.toAffineBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.genPow ha) ''ᵁ ⊤) := by
  intro x hx
  have h := Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span J D.toAffineBlowup D.isLocallyGeneratedByNonZeroDivisor_comap_toAffineBlowup_comp x (D.genPow ha)
    ⟨⟨O a, D.hO a ha⟩, hx, by
      rw [D.toAffineBlowup_comp_toSpec, D.ideal_comap_eq_span_pow ha]
      simp [genPow, map_pow]⟩
  show D.toAffineBlowup.base x ∈ (Desingularization.Blowup.affineBlowupChart J (D.genPow ha) ''ᵁ ⊤)
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact h

theorem map_basicOpen_mem_nonZeroDivisors {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

theorem preimage_image_affineBlowupChart_le (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    D.toAffineBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.genPow ha) ''ᵁ ⊤) ≤ O a := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := D.hcov x
  have hOb := D.hO b hb
  obtain ⟨s, hsle, hxs⟩ := hOb.exists_basicOpen_le ⟨x, hx⟩ hxb
  have hVb : X.basicOpen s ≤ O b := X.basicOpen_le s
  have hVaff : IsAffineOpen (X.basicOpen s) := hOb.basicOpen s
  have e1 := Desingularization.Blowup.comap_specIdealSheaf_ideal_eq_span J D.toAffineBlowup (D.genPow ha) ⟨X.basicOpen s, hVaff⟩ hsle
  rw [D.toAffineBlowup_comp_toSpec] at e1
  have e2 := Desingularization.Blowup.comap_specIdealSheaf_ideal J ρ ⟨X.basicOpen s, hVaff⟩
  have eres : Desingularization.Blowup.sectionsRingHom ρ (X.basicOpen s) =
      (X.presheaf.map (homOfLE hVb).op).hom.comp (Desingularization.Blowup.sectionsRingHom ρ (O b)) :=
    RingHom.ext fun r => Desingularization.Blowup.sectionsRingHom_restrict ρ hVb r
  have e3 : Ideal.map (Desingularization.Blowup.sectionsRingHom ρ (O b)) J = Ideal.span {Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) ^ d} := by
    rw [← Desingularization.Blowup.comap_specIdealSheaf_ideal J ρ ⟨O b, hOb⟩]; exact D.ideal_comap_eq_span_pow hb
  rw [eres, ← Ideal.map_map, e3, Ideal.map_span, Set.image_singleton] at e2
  rw [e2] at e1
  set res := (X.presheaf.map (homOfLE hVb).op).hom
  obtain ⟨t, ht⟩ := D.h6 b hb a ha
  have hy1 : Desingularization.Blowup.sectionsRingHom ρ (X.basicOpen s) ((D.genPow ha : J) : R) =
      res (Desingularization.Blowup.sectionsRingHom ρ (O b) (g b)) ^ d * res t ^ d := by
    rw [eres]
    simp only [genPow, RingHom.comp_apply, map_pow]
    rw [← ht, map_mul, mul_pow]
  have hnzd : res (Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) ^ d) ∈ nonZeroDivisors Γ(X, X.basicOpen s) :=
    map_basicOpen_mem_nonZeroDivisors hOb s (_root_.pow_mem (D.hα b hb) d) hVb
  have hmem : res (Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) ^ d) ∈
      Ideal.span {Desingularization.Blowup.sectionsRingHom ρ (X.basicOpen s) ((D.genPow ha : J) : R)} := by
    rw [← e1]; exact Ideal.mem_span_singleton_self _
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hmem
  rw [hy1, map_pow] at hw
  have hunit : IsUnit (res t) := by
    have h0 : res (Desingularization.Blowup.sectionsRingHom ρ (O b) (g b)) ^ d * (w * res t ^ d - 1) = 0 := by
      linear_combination hw
    have h1 : w * res t ^ d - 1 = 0 := by
      rw [← map_pow] at h0
      exact (mem_nonZeroDivisors_iff.mp hnzd).1 _ (by rw [mul_comm]; rw [mul_comm] at h0; exact h0)
    have h2 : res t ^ d * w = 1 := by linear_combination h1
    exact IsUnit.of_mul_eq_one (res t ^ (d - 1) * w) (by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel D.hd]; exact h2)
  have hxt : x ∈ X.basicOpen (res t) := by
    rw [X.basicOpen_of_isUnit hunit]; exact hxs
  have hbo' := D.hbo a ha b hb t ht
  have : X.basicOpen (res t) ≤ X.basicOpen t := by
    rw [Scheme.basicOpen_res]; exact inf_le_right
  exact hbo' (this hxt)

theorem preimage_image_affineBlowupChart_eq (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    D.toAffineBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.genPow ha) ''ᵁ ⊤) = O a :=
  le_antisymm (D.preimage_image_affineBlowupChart_le ha) (D.le_preimage_image_affineBlowupChart ha)

end LocalBlowupCriterion

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
