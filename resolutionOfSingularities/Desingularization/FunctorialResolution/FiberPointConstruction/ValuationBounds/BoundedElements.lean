import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.RefinedCharts
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.EvaluationNorms
import Desingularization.FunctorialResolution.SmoothPairIndependence.MaximalNormGenerators
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.BoundedElements
universe u

section

noncomputable section

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  {κ : Type u} [Field κ] (φ : K →+* KB) (Dv : Subalgebra B KB) (η : Dv →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded (w : KB) (N : Submodule A K) (R : ℝ) : Prop := ∀ x ∈ N, ∃ h : w * φ x ∈ Dv, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) ≤ R

variable {φ Dv η}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_mul {w₁ w₂ : KB} {N₁ N₂ : Submodule A K} {R₁ R₂ : ℝ} (h₁ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η w₁ N₁ R₁)
    (h₂ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η w₂ N₂ R₂) (hR₁ : 0 ≤ R₁) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η (w₁ * w₂) (N₁ * N₂) (R₁ * R₂) := by
  intro a ha
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · obtain ⟨hx1, hx2⟩ := h₁ x hx
    obtain ⟨hy1, hy2⟩ := h₂ y hy
    have e : w₁ * w₂ * φ (x * y) = (w₁ * φ x) * (w₂ * φ y) := by rw [map_mul]; ring
    have hm : w₁ * w₂ * φ (x * y) ∈ Dv := by rw [e]; exact Dv.mul_mem hx1 hy1
    refine ⟨hm, ?_⟩
    have e2 : (⟨w₁ * w₂ * φ (x * y), hm⟩ : Dv) = ⟨_, hx1⟩ * ⟨_, hy1⟩ := Subtype.ext e
    rw [e2, map_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
    exact mul_le_mul hx2 hy2 (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) hR₁
  · obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have e : w₁ * w₂ * φ (x + y) = w₁ * w₂ * φ x + w₁ * w₂ * φ y := by rw [map_add, mul_add]
    have hm : w₁ * w₂ * φ (x + y) ∈ Dv := by rw [e]; exact Dv.add_mem hx1 hy1
    refine ⟨hm, ?_⟩
    have e2 : (⟨w₁ * w₂ * φ (x + y), hm⟩ : Dv) = ⟨_, hx1⟩ + ⟨_, hy1⟩ := Subtype.ext e
    rw [e2, map_add]
    exact (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx2 hy2)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_one (a : A →+* B) (hφ : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (a x)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η 1 (1 : Submodule A K) 1 := by
  intro x hx
  obtain ⟨b, rfl⟩ := Submodule.mem_one.1 hx
  have e : (1 : KB) * φ (algebraMap A K b) = algebraMap B KB (a b) := by rw [one_mul, hφ]
  exact ⟨by rw [e]; exact Dv.algebraMap_mem _, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_pow (a : A →+* B) (hφ : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (a x)) {w : KB}
    {N : Submodule A K} {R : ℝ} (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η w N R) (hR : 0 ≤ R) : ∀ j : ℕ, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η (w ^ j) (N ^ j) (R ^ j)
  | 0 => by rw [pow_zero, pow_zero, pow_zero]; exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_one a hφ
  | j + 1 => by
    rw [pow_succ, pow_succ, pow_succ]
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_mul (valuationBounded_pow a hφ h hR j) h (pow_nonneg hR j)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_ofIdeal (a : A →+* B) (hφ : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (a x)) (I : Ideal A)
    {R : ℝ} (hI : ∀ s ∈ I, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap B Dv (a s))) ≤ R) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η 1 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I) R := by
  rintro _ ⟨s, hs, rfl⟩
  change ∃ h : (1 : KB) * φ (algebraMap A K s) ∈ Dv, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) ≤ R
  have e : (1 : KB) * φ (algebraMap A K s) = algebraMap B KB (a s) := by rw [one_mul, hφ]
  have hm : (1 : KB) * φ (algebraMap A K s) ∈ Dv := by rw [e]; exact Dv.algebraMap_mem _
  refine ⟨hm, ?_⟩
  have e2 : (⟨(1 : KB) * φ (algebraMap A K s), hm⟩ : Dv) = algebraMap B Dv (a s) := Subtype.ext (e.trans rfl)
  rw [e2]; exact hI s hs

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.dvd_of_integral_equation {R : Type*} [CommRing R] (η : R →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) {c : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} (hc : c ≠ 0) (z : R) (d : ℕ) (α : ℕ → R)
    (hα : ∀ j, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (α j)) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c ^ j)
    (he : z ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), α (j + 1) * z ^ (d - j) = 0) : c ∣ η z := by
  rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.dvd_iff_hahnNorm_le hc]
  by_contra hlt
  push_neg at hlt
  have hN0 : 0 ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _
  have hXpos : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z) := hN0.trans_lt hlt
  have hX := congrArg η he
  simp only [map_add, map_sum, map_mul, map_pow, map_zero] at hX
  have hsum : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (∑ j ∈ Finset.range (d + 1), η (α (j + 1)) * η z ^ (d - j)) < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z) ^ (d + 1) := by
    apply _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.norm_sum_lt _ _ (pow_pos hXpos _)
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.evaluationNorm_pow]
    calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (α (j + 1))) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z) ^ (d - j) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c ^ (j + 1) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z) ^ (d - j) :=
          mul_le_mul_of_nonneg_right (hα (j + 1)) (pow_nonneg (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) _)
      _ < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z) ^ (j + 1) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z) ^ (d - j) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hN0 (Nat.succ_ne_zero j)) (pow_pos hXpos _)
      _ ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z) ^ (d + 1) := by
          rw [← pow_add]; exact le_of_eq (by congr 1; omega)
  have heq := eq_neg_of_add_eq_zero_left hX
  have h2 := congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm heq
  rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_neg, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.evaluationNorm_pow] at h2
  linarith

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.dvd_of_isIntegralOverSubmodule (hDic : ∀ z : KB, IsIntegral Dv z → z ∈ Dv) {N : Submodule A K} {w : KB} {c : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ}
    (hc : c ≠ 0) (hw : ∀ j, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η (w ^ j) (N ^ j) (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c ^ j)) {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) :
    ∃ h : w * φ x ∈ Dv, c ∣ η ⟨_, h⟩ := by
  obtain ⟨d, a, ha, he⟩ := hx
  let α : ℕ → Dv := fun j => ⟨_, (hw j (a j) (ha j)).1⟩
  have key : ∀ j ∈ Finset.range (d + 1), (w ^ (j + 1) * φ (a (j + 1))) * (w * φ x) ^ (d - j) =
      w ^ (d + 1) * (φ (a (j + 1)) * φ x ^ (d - j)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [mul_pow, show w ^ (d + 1) = w ^ (j + 1) * w ^ (d - j) by rw [← pow_add]; congr 1; omega]
    ring
  have heK : (w * φ x) ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), (w ^ (j + 1) * φ (a (j + 1))) * (w * φ x) ^ (d - j)
      = 0 := by
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add]
    have h := congrArg φ he
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
    rw [h, mul_zero]
  have hz : w * φ x ∈ Dv := hDic _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isIntegral_of_monic_equation α (n := d) heK)
  refine ⟨hz, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.dvd_of_integral_equation η hc ⟨_, hz⟩ d α (fun j => (hw j (a j) (ha j)).2) (Subtype.ext ?_)⟩
  simpa using heK

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.BoundedElements
