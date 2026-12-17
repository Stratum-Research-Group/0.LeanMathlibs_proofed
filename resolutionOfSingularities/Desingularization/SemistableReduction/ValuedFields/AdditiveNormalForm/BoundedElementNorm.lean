import Mathlib
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UltrametricQuotientNorm

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  (t : ℕ → ℝ) (U : Ultrafilter ℕ)

noncomputable def map (x : ∀ n, H n) (n : ℕ) : ℝ := ‖x n‖ ^ (1 / t n)

def HasBound (x : ∀ n, H n) : Prop := ∃ C : ℝ, ∀ n, ‖x n‖ ≤ Real.exp (C * t n)

noncomputable def norm (x : ∀ n, H n) : ℝ := limUnder (U : Filter ℕ) (map t x)

variable {t}

lemma seminorm_nonneg (x : ∀ n, H n) (n : ℕ) : 0 ≤ map t x n := Real.rpow_nonneg (norm_nonneg _) _

lemma seminorm_le (ht : ∀ n, 0 < t n) {x : ∀ n, H n} {C : ℝ} {n : ℕ} (h : ‖x n‖ ≤ Real.exp (C * t n)) :
    map t x n ≤ Real.exp C := by
  have hpos := ht n
  have h1 : map t x n ≤ (Real.exp (C * t n)) ^ (1 / t n) :=
    Real.rpow_le_rpow (norm_nonneg _) h (by positivity)
  rw [← Real.exp_mul] at h1
  have h2 : C * t n * (1 / t n) = C := by field_simp
  rwa [h2] at h1

lemma tendsto_norm (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : HasBound t x) :
    Tendsto (map t x) U (𝓝 (norm t U x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C, hC⟩ := hx
  have hle : (↑(U.map (map t x)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (Real.exp C)) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun n => ⟨seminorm_nonneg x n, seminorm_le ht (hC n)⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (map t x)) hle
  refine ⟨a, ?_⟩
  rw [Ultrafilter.coe_map] at ha
  exact ha

lemma norm_eq (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : HasBound t x) {a : ℝ}
    (h : Tendsto (map t x) U (𝓝 a)) : norm t U x = a :=
  tendsto_nhds_unique (tendsto_norm U ht hx) h

lemma bounded_zero : HasBound t (0 : ∀ n, H n) :=
  ⟨0, fun n => by rw [Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le⟩

lemma bounded_one : HasBound t (1 : ∀ n, H n) := ⟨0, fun n => by simp⟩

lemma bounded_neg {x : ∀ n, H n} (hx : HasBound t x) : HasBound t (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun n => by rw [Pi.neg_apply, norm_neg]; exact hC n⟩

lemma bounded_add (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : HasBound t x) (hy : HasBound t y) : HasBound t (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨max C D, fun n => ?_⟩
  rw [Pi.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hC n).trans ?_) ((hD n).trans ?_))
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (ht n).le)
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht n).le)

lemma bounded_mul {x y : ∀ n, H n} (hx : HasBound t x) (hy : HasBound t y) : HasBound t (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨C + D, fun n => ?_⟩
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hC n) (hD n) (norm_nonneg _) (Real.exp_pos _).le

lemma bounded_sub (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : HasBound t x) (hy : HasBound t y) : HasBound t (x - y) := by
  rw [sub_eq_add_neg]
  exact bounded_add ht hx (bounded_neg hy)

lemma seminorm_mul (x y : ∀ n, H n) (n : ℕ) : map t (x * y) n = map t x n * map t y n := by
  simp only [map, Pi.mul_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

lemma seminorm_add_le (ht : ∀ n, 0 < t n) (x y : ∀ n, H n) (n : ℕ) :
    map t (x + y) n ≤ max (map t x n) (map t y n) := by
  have hpos := ht n
  have hs : (0 : ℝ) ≤ 1 / t n := by positivity
  simp only [map, Pi.add_apply]
  rw [← Real.rpow_max (norm_nonneg _) (norm_nonneg _) hs]
  exact Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) hs

lemma norm_mul (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : HasBound t x) (hy : HasBound t y) :
    norm t U (x * y) = norm t U x * norm t U y :=
  norm_eq U ht (bounded_mul hx hy) (((tendsto_norm U ht hx).mul (tendsto_norm U ht hy)).congr
    fun n => (seminorm_mul x y n).symm)

lemma norm_add_le (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : HasBound t x) (hy : HasBound t y) :
    norm t U (x + y) ≤ max (norm t U x) (norm t U y) :=
  le_of_tendsto_of_tendsto (tendsto_norm U ht (bounded_add ht hx hy))
    ((tendsto_norm U ht hx).max (tendsto_norm U ht hy)) (Eventually.of_forall fun n => seminorm_add_le ht x y n)

lemma norm_nonneg (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : HasBound t x) : 0 ≤ norm t U x :=
  ge_of_tendsto (tendsto_norm U ht hx) (Eventually.of_forall fun n => seminorm_nonneg x n)

lemma norm_one (ht : ∀ n, 0 < t n) : norm t U (1 : ∀ n, H n) = 1 :=
  norm_eq U ht bounded_one (tendsto_const_nhds.congr fun n => by simp [map])

lemma norm_zero (ht : ∀ n, 0 < t n) : norm t U (0 : ∀ n, H n) = 0 :=
  norm_eq U ht bounded_zero (tendsto_const_nhds.congr fun n => by
    have hpos := ht n
    simp only [map, Pi.zero_apply, _root_.norm_zero]
    rw [Real.zero_rpow (by positivity)])

lemma norm_neg (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : HasBound t x) : norm t U (-x) = norm t U x :=
  norm_eq U ht (bounded_neg hx) ((tendsto_norm U ht hx).congr fun n => by simp [map])

lemma norm_congr (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : HasBound t x) (hy : HasBound t y)
    (h : ∀ᶠ n in (U : Filter ℕ), x n = y n) : norm t U x = norm t U y :=
  (norm_eq U ht hy ((tendsto_norm U ht hx).congr' (h.mono fun n hn => by simp only [map, hn]))).symm

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UltrametricQuotientNorm
