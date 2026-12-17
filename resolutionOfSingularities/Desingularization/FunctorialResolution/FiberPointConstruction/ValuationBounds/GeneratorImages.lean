import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ReesDegrees
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.GoodPointsFromValuationData
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.BoundedElements
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.RefinedCharts
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.MaximalNormGenerators
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.GeneratorImages
universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.isIntegralOverSubmodule_mul {N N' : Submodule A K} {w : K} (hN : ∀ j, ∀ a ∈ N ^ j, w ^ j * a ∈ N' ^ j) {x : K}
    (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N' (w * x) := by
  obtain ⟨d, a, ha, he⟩ := hx
  refine ⟨d, fun j => w ^ j * a j, fun j => hN j _ (ha j), ?_⟩
  have h : (w * x) ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), (w ^ (j + 1) * a (j + 1)) * (w * x) ^ (d - j) =
      w ^ (d + 1) * (x ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), a (j + 1) * x ^ (d - j)) := by
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d := by simp at hj; omega
    rw [mul_pow, show w ^ (d + 1) = w ^ (j + 1) * w ^ (d - j) by rw [← pow_add]; congr 1; omega]
    ring
  rw [h, he, mul_zero]

variable {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_reesDegree_one_zero (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {e : K} (he : e ∈ 𝔈) : e ∈ Q.piece (1, 0) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ]
  refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.isIntegralOverSubmodule_of_mem ?_
  simpa using he

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_mul_mem_reesDegree_zero_one (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {x : K} (hx : x ∈ Q.piece (1, 0)) {s : A} (hs : s ∈ IS) :
    algebraMap A K s * x ∈ Q.piece (0, 1) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ] at hx ⊢
  refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.isIntegralOverSubmodule_mul (fun j a ha => ?_) hx
  have ha' : a ∈ 𝔈 ^ j := by simpa using ha
  have hs' : algebraMap A K s ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS := ⟨s, hs, rfl⟩
  have hw : algebraMap A K s ^ j ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ j := Submodule.pow_mem_pow _ hs' j
  have h : algebraMap A K s ^ j * a ∈ (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ j := by
    rw [mul_pow, mul_comm (algebraMap A K s ^ j)]; exact Submodule.mul_mem_mul ha' hw
  simpa using h

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.generator_mem_reesDegree_one_one (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) : C.chartGenerator i ∈ Q.piece (1, 1) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ]
  refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.isIntegralOverSubmodule_of_mem ?_
  have h : C.chartGenerator i ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  rw [show (1, 1).1 + (1, 1).2 = 2 by rfl, pow_two, pow_one, mul_assoc]
  exact h

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  {κ : Type u} [Field κ] {φ : K →+* KB} {Dv : Subalgebra B KB} {η : Dv →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul (r : KB) (b : B) (z : KB) : r * (b • z) = algebraMap B KB b * (r * z) := by
  rw [Algebra.smul_def]; ring

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_span (a : A →+* B) (hφ : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (a x)) {G : Set K} {w : KB}
    {R : ℝ} (hR : 0 ≤ R) (hG : ∀ x ∈ G, ∃ h : w * φ x ∈ Dv, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) ≤ R) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η w (Submodule.span A G) R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero =>
    have h0 : w * φ 0 ∈ Dv := by rw [map_zero, mul_zero]; exact Dv.zero_mem
    refine ⟨h0, ?_⟩
    rw [show (⟨w * φ 0, h0⟩ : Dv) = 0 from Subtype.ext (by simp), map_zero, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact hR
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have e : w * φ (x + y) = w * φ x + w * φ y := by rw [map_add, mul_add]
    have hm : w * φ (x + y) ∈ Dv := by rw [e]; exact Dv.add_mem hx1 hy1
    refine ⟨hm, ?_⟩
    rw [show (⟨w * φ (x + y), hm⟩ : Dv) = ⟨_, hx1⟩ + ⟨_, hy1⟩ from Subtype.ext e, map_add]
    exact (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx2 hy2)
  | smul c x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    have e : w * φ (c • x) = algebraMap B KB (a c) * (w * φ x) := by rw [Algebra.smul_def, map_mul, hφ]; ring
    have hm : w * φ (c • x) ∈ Dv := by rw [e]; exact Dv.mul_mem (Dv.algebraMap_mem _) hx1
    refine ⟨hm, ?_⟩
    rw [show (⟨w * φ (c • x), hm⟩ : Dv) = algebraMap B Dv (a c) * ⟨_, hx1⟩ from Subtype.ext e, map_mul,
      _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
    exact (mul_le_of_le_one_left (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _)).trans hx2

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_bound_of_mem_span {M : Set K} {r : KB} {R : ℝ} (hR : 0 ≤ R) (hM : ∀ x ∈ M, ∃ h : r * φ x ∈ Dv, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) ≤ R)
    {z : KB} (hz : z ∈ Submodule.span B (φ '' M)) : ∃ h : r * z ∈ Dv, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) ≤ R := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨x, hx, rfl⟩ := hz; exact hM x hx
  | zero =>
    have h0 : r * 0 ∈ Dv := by rw [mul_zero]; exact Dv.zero_mem
    refine ⟨h0, ?_⟩
    rw [show (⟨r * 0, h0⟩ : Dv) = 0 from Subtype.ext (by simp), map_zero, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact hR
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have hm : r * (x + y) ∈ Dv := by rw [mul_add]; exact Dv.add_mem hx1 hy1
    refine ⟨hm, ?_⟩
    rw [show (⟨r * (x + y), hm⟩ : Dv) = ⟨_, hx1⟩ + ⟨_, hy1⟩ from Subtype.ext (mul_add _ _ _), map_add]
    exact (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx2 hy2)
  | smul c x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    have hm : r * (c • x) ∈ Dv := by rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul]; exact Dv.mul_mem (Dv.algebraMap_mem _) hx1
    refine ⟨hm, ?_⟩
    rw [show (⟨r * (c • x), hm⟩ : Dv) = algebraMap B Dv c * ⟨_, hx1⟩ from Subtype.ext (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul _ _ _), map_mul,
      _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
    exact (mul_le_of_le_one_left (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _)).trans hx2

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_attained_bound_of_mem_span {M : Submodule A K} {r : KB} (hM : ∀ x ∈ M, r * φ x ∈ Dv) {z : KB}
    (hz : z ∈ Submodule.span B (φ '' (M : Set K))) :
    ∃ h : r * z ∈ Dv, ∃ (m : K) (hm : m ∈ M), _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, hM m hm⟩) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨hM x hx, x, hx, le_rfl⟩
  | zero =>
    have h0 : r * 0 ∈ Dv := by rw [mul_zero]; exact Dv.zero_mem
    refine ⟨h0, 0, M.zero_mem, ?_⟩
    rw [show (⟨r * 0, h0⟩ : Dv) = 0 from Subtype.ext (by simp), map_zero, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _
  | add x y _ _ hx hy =>
    obtain ⟨hx1, mx, hmx, hx2⟩ := hx
    obtain ⟨hy1, my, hmy, hy2⟩ := hy
    have hm : r * (x + y) ∈ Dv := by rw [mul_add]; exact Dv.add_mem hx1 hy1
    refine ⟨hm, ?_⟩
    rw [show (⟨r * (x + y), hm⟩ : Dv) = ⟨_, hx1⟩ + ⟨_, hy1⟩ from Subtype.ext (mul_add _ _ _), map_add]
    rcases le_total (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, hM mx hmx⟩)) (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, hM my hmy⟩)) with h | h
    · exact ⟨my, hmy, (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le (hx2.trans h) hy2)⟩
    · exact ⟨mx, hmx, (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx2 (hy2.trans h))⟩
  | smul c x _ hx =>
    obtain ⟨hx1, mx, hmx, hx2⟩ := hx
    have hm : r * (c • x) ∈ Dv := by rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul]; exact Dv.mul_mem (Dv.algebraMap_mem _) hx1
    refine ⟨hm, mx, hmx, ?_⟩
    rw [show (⟨r * (c • x), hm⟩ : Dv) = algebraMap B Dv c * ⟨_, hx1⟩ from Subtype.ext (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul _ _ _), map_mul,
      _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
    exact (mul_le_of_le_one_left (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _)).trans hx2

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_mem_of_mem_span {M : Set K} {r : KB} (hM : ∀ x ∈ M, r * φ x ∈ Dv) {z : KB} (hz : z ∈ Submodule.span B (φ '' M)) :
    r * z ∈ Dv := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨x, hx, rfl⟩ := hz; exact hM x hx
  | zero => rw [mul_zero]; exact Dv.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact Dv.add_mem hx hy
  | smul c x _ hx => rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul]; exact Dv.mul_mem (Dv.algebraMap_mem _) hx

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  {κ : Type u} [Field κ]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_bounded_repr {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hcu : ∀ i, IsUnit (C.chartGenerator i))
    (hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i) (hnnU : ∀ i l, IsUnit (C.centerGenerator i l)) (φ : K →+* KB) (Dv : Subalgebra B KB)
    (η : Dv →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (r : KB) (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (hD : ∀ f ∈ C.secondChartAlgebra i l, φ f ∈ Dv)
    (hmem : ∀ ν x, x ∈ Q.piece ν → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * φ x ∈ Dv)
    (hc : ∀ h : r ^ 2 * φ (C.chartGenerator i) ∈ Dv, η ⟨_, h⟩ ≠ 0) (hgl : ∀ h : φ (C.centerGenerator i l) ∈ Dv, η ⟨_, h⟩ ≠ 0) :
    ∀ f : C.secondChartAlgebra i l, ∃ (ν : ℕ × ℕ) (xa xb : K) (_ : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      (f : K) * xb = xa ∧ η ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * φ xb, hmem ν xb hb⟩ ≠ 0 := by
  intro f
  have hcM : C.chartGenerator i ∈ Q.piece (1, 1) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.generator_mem_reesDegree_one_one hQ C hspan i
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_mul_mem_chart_of_mem_refinedChart C i l (hnnX i l) (hnnX i) (hnnU i l) f.2
  obtain ⟨k, x, hx, hxy⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_mul_mem_reesDegree hQ C hspan i (hcu i) hN
  obtain ⟨kg, xg, hxg, hxgy⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_mul_mem_reesDegree hQ C hspan i (hcu i) (hnnX i l)
  have hbM : C.chartGenerator i ^ k * xg ^ N ∈ Q.piece (k + N * kg, k + N * kg) := by
    have := Q.mul_mem_piece _ _ _ _ (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.pow_mem_reesDegree_nsmul Q hcM k) (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.pow_mem_reesDegree_nsmul Q hxg N)
    convert this using 2
    ext <;> simp
  have haM : x * C.chartGenerator i ^ (N * kg) ∈ Q.piece (k + N * kg, k + N * kg) := by
    have := Q.mul_mem_piece _ _ _ _ hx (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.pow_mem_reesDegree_nsmul Q hcM (N * kg))
    convert this using 2
    ext <;> simp
  refine ⟨_, _, _, haM, hbM, ?_, ?_⟩
  · rw [← hxy, ← hxgy]; ring
  · have hc' : r ^ 2 * φ (C.chartGenerator i) ∈ Dv := by
      have := hmem (1, 1) _ hcM; simpa [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower] using this
    have hg' : φ (C.centerGenerator i l) ∈ Dv := hD _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i l (hnnX i l))
    have e : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (k + N * kg, k + N * kg) * φ (C.chartGenerator i ^ k * xg ^ N) =
        (r ^ 2 * φ (C.chartGenerator i)) ^ k * (φ (C.centerGenerator i l) * (r ^ 2 * φ (C.chartGenerator i)) ^ kg) ^ N := by
      rw [← hxgy]; simp only [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower, map_mul, map_pow]; ring
    have e2 : (⟨_, hmem _ _ hbM⟩ : Dv) = ⟨_, hc'⟩ ^ k * (⟨_, hg'⟩ * ⟨_, hc'⟩ ^ kg) ^ N :=
      Subtype.ext (by simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]; exact e)
    rw [e2, map_mul, map_pow, map_pow, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hc _)) (pow_ne_zero _ (mul_ne_zero (hgl _) (pow_ne_zero _ (hc _))))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.normalizedGenerator_image_ne_zero {IS : Ideal A} (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) (l : Fin (C.centerCount i))
    (hgu : IsUnit (C.centerGenerator i l)) {e : ℕ}
    (he : ∀ s ∈ IS ^ e, algebraMap A K s ∈ Submodule.span (C.chartAlgebra i) (Set.range (C.centerGenerator i)))
    (φ : K →+* KB) (Dv : Subalgebra B KB) (η : Dv →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (hD : ∀ f ∈ C.secondChartAlgebra i l, φ f ∈ Dv) {σ : A}
    (hσ : σ ∈ IS) (hσ0 : ∀ h : φ (algebraMap A K σ) ∈ Dv, η ⟨_, h⟩ ≠ 0) :
    ∀ h : φ (C.centerGenerator i l) ∈ Dv, η ⟨_, h⟩ ≠ 0 := by
  intro hg h0
  have hs := he (σ ^ e) (Ideal.pow_mem_pow hσ e)
  rw [map_pow] at hs
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (C.chartAlgebra i)).1 hs
  obtain ⟨w, hwdef⟩ : ∃ w : K, w = ∑ m, (c m : K) * (C.centerGenerator i m * Ring.inverse (C.centerGenerator i l)) := ⟨_, rfl⟩
  have hw : w ∈ C.secondChartAlgebra i l := hwdef ▸
    Subalgebra.sum_mem _ fun m _ => Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i l (c m).2)
      (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.adjoin_ratios_le_normalizedBlowup (A := A) _ _ _ (Algebra.subset_adjoin (Or.inr ⟨_, ⟨m, rfl⟩, rfl⟩)))
  have hcw : algebraMap A K σ ^ e = C.centerGenerator i l * w := by
    rw [← hc, hwdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, show C.centerGenerator i l * ((c m : K) * (C.centerGenerator i m * Ring.inverse (C.centerGenerator i l))) =
      (c m : K) * C.centerGenerator i m * (C.centerGenerator i l * Ring.inverse (C.centerGenerator i l)) by ring, Ring.mul_inverse_cancel _ hgu, mul_one]
  have hσD : φ (algebraMap A K σ) ∈ Dv := hD _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i l ((C.chartAlgebra i).algebraMap_mem σ))
  have hDv : (⟨φ (algebraMap A K σ), hσD⟩ : Dv) ^ e = ⟨φ (C.centerGenerator i l), hg⟩ * ⟨φ w, hD _ hw⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
    rw [← map_pow, hcw, map_mul]
  apply hσ0 hσD
  have := congrArg η hDv
  rw [map_pow, map_mul, h0, zero_mul] at this
  exact (pow_eq_zero_iff'.1 this).1

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.generator_image_ne_zero {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hcu : ∀ i, IsUnit (C.chartGenerator i))
    (i' : Fin C.chartCount) (l' : Fin (C.centerCount i')) (φ : K →+* KB) (Dv : Subalgebra B KB) (η : Dv →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (r : KB)
    (hD : ∀ f ∈ C.secondChartAlgebra i' l', φ f ∈ Dv) (hmem : ∀ x ∈ Q.piece (1, 1), r ^ 2 * φ x ∈ Dv) {z : KB}
    (hz : z ∈ Submodule.span B (φ '' (Q.piece (1, 1) : Set K))) (hzD : r ^ 2 * z ∈ Dv) (hz0 : η ⟨_, hzD⟩ ≠ 0) :
    ∀ h : r ^ 2 * φ (C.chartGenerator i') ∈ Dv, η ⟨_, h⟩ ≠ 0 := by
  intro h0 hc0
  have key : ∀ z ∈ Submodule.span B (φ '' (Q.piece (1, 1) : Set K)), ∃ (h : r ^ 2 * z ∈ Dv) (w : Dv),
      (⟨_, h⟩ : Dv) = w * ⟨_, h0⟩ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      have hq : x * Ring.inverse (C.chartGenerator i') ^ 1 ∈ C.chartAlgebra i' := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mul_inverse_pow_mem_chart hQ C hspan i' hx
      rw [pow_one] at hq
      refine ⟨hmem x hx, ⟨_, hD _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i' l' hq)⟩, Subtype.ext ?_⟩
      simp only [MulMemClass.coe_mul]
      have e : φ x = φ (x * Ring.inverse (C.chartGenerator i')) * φ (C.chartGenerator i') := by
        rw [← map_mul, mul_assoc, Ring.inverse_mul_cancel _ (hcu i'), mul_one]
      rw [e]; ring
    | zero => exact ⟨by rw [mul_zero]; exact Dv.zero_mem, 0, Subtype.ext (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, wx, hwx⟩ := hx
      obtain ⟨hy1, wy, hwy⟩ := hy
      refine ⟨by rw [mul_add]; exact Dv.add_mem hx1 hy1, wx + wy, Subtype.ext ?_⟩
      have ex := congrArg Subtype.val hwx
      have ey := congrArg Subtype.val hwy
      simp only [MulMemClass.coe_mul, AddMemClass.coe_add] at ex ey ⊢
      rw [mul_add, ex, ey, add_mul]
    | smul c x _ hx =>
      obtain ⟨hx1, wx, hwx⟩ := hx
      have hm : r ^ 2 * (c • x) ∈ Dv := by
        rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul]; exact Dv.mul_mem (Dv.algebraMap_mem _) hx1
      refine ⟨hm, algebraMap B Dv c * wx, Subtype.ext ?_⟩
      have ex := congrArg Subtype.val hwx
      simp only [MulMemClass.coe_mul] at ex ⊢
      rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_smul_eq_algebraMap_mul, ex]; simp only [Subalgebra.coe_algebraMap]; ring
  obtain ⟨h1, w, hw⟩ := key z hz
  apply hz0
  rw [show (⟨_, hzD⟩ : Dv) = ⟨_, h1⟩ from rfl, hw, map_mul, hc0, mul_zero]

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.GeneratorImages
