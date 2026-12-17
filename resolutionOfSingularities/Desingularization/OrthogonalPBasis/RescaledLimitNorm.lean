import Mathlib

open Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  (t : ℕ → ℝ) (U : Ultrafilter ℕ)

noncomputable def rescaledNorm (x : ∀ n, H n) (n : ℕ) : ℝ := ‖x n‖ ^ (1 / t n)

def IsExponentiallyBounded (x : ∀ n, H n) : Prop := ∃ C : ℝ, ∀ n, ‖x n‖ ≤ Real.exp (C * t n)

noncomputable def limitNorm (x : ∀ n, H n) : ℝ := limUnder (U : Filter ℕ) (rescaledNorm t x)

variable {t}

lemma rescaledNorm_nonneg (x : ∀ n, H n) (n : ℕ) : 0 ≤ rescaledNorm t x n := Real.rpow_nonneg (norm_nonneg _) _

lemma rescaledNorm_le_exp (ht : ∀ n, 0 < t n) {x : ∀ n, H n} {C : ℝ} {n : ℕ} (h : ‖x n‖ ≤ Real.exp (C * t n)) :
    rescaledNorm t x n ≤ Real.exp C := by
  have h1 : rescaledNorm t x n ≤ (Real.exp (C * t n)) ^ (1 / t n) :=
    Real.rpow_le_rpow (norm_nonneg _) h (by have := ht n; positivity)
  rw [← Real.exp_mul] at h1
  have h2 : C * t n * (1 / t n) = C := by field_simp [(ht n).ne']
  rwa [h2] at h1

lemma tendsto_rescaledNorm_limitNorm (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) :
    Tendsto (rescaledNorm t x) U (𝓝 (limitNorm t U x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C, hC⟩ := hx
  have hle : (↑(U.map (rescaledNorm t x)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (Real.exp C)) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun n => ⟨rescaledNorm_nonneg x n, rescaledNorm_le_exp ht (hC n)⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (rescaledNorm t x)) hle
  exact ⟨a, by rw [Ultrafilter.coe_map] at ha; exact ha⟩

lemma limitNorm_eq_of_tendsto (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) {a : ℝ}
    (h : Tendsto (rescaledNorm t x) U (𝓝 a)) : limitNorm t U x = a :=
  tendsto_nhds_unique (tendsto_rescaledNorm_limitNorm U ht hx) h

lemma isExponentiallyBounded_zero : IsExponentiallyBounded t (0 : ∀ n, H n) :=
  ⟨0, fun n => by rw [Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le⟩

lemma isExponentiallyBounded_one : IsExponentiallyBounded t (1 : ∀ n, H n) := ⟨0, fun n => by simp⟩

lemma isExponentiallyBounded_neg {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) : IsExponentiallyBounded t (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun n => by rw [Pi.neg_apply, norm_neg]; exact hC n⟩

lemma isExponentiallyBounded_add (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) : IsExponentiallyBounded t (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨max C D, fun n => ?_⟩
  rw [Pi.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hC n).trans ?_) ((hD n).trans ?_))
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (ht n).le)
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht n).le)

lemma isExponentiallyBounded_mul {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) : IsExponentiallyBounded t (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨C + D, fun n => ?_⟩
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hC n) (hD n) (norm_nonneg _) (Real.exp_pos _).le

lemma isExponentiallyBounded_sub (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) : IsExponentiallyBounded t (x - y) := by
  rw [sub_eq_add_neg]; exact isExponentiallyBounded_add ht hx (isExponentiallyBounded_neg hy)

lemma rescaledNorm_mul (x y : ∀ n, H n) (n : ℕ) : rescaledNorm t (x * y) n = rescaledNorm t x n * rescaledNorm t y n := by
  simp only [rescaledNorm, Pi.mul_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

lemma rescaledNorm_add_le (ht : ∀ n, 0 < t n) (x y : ∀ n, H n) (n : ℕ) :
    rescaledNorm t (x + y) n ≤ max (rescaledNorm t x n) (rescaledNorm t y n) := by
  have hs : (0 : ℝ) ≤ 1 / t n := by have := ht n; positivity
  simp only [rescaledNorm, Pi.add_apply]
  rw [← Real.rpow_max (norm_nonneg _) (norm_nonneg _) hs]
  exact Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) hs

lemma limitNorm_mul (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) :
    limitNorm t U (x * y) = limitNorm t U x * limitNorm t U y :=
  limitNorm_eq_of_tendsto U ht (isExponentiallyBounded_mul hx hy) (((tendsto_rescaledNorm_limitNorm U ht hx).mul (tendsto_rescaledNorm_limitNorm U ht hy)).congr
    fun n => (rescaledNorm_mul x y n).symm)

lemma limitNorm_add_le (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) :
    limitNorm t U (x + y) ≤ max (limitNorm t U x) (limitNorm t U y) :=
  le_of_tendsto_of_tendsto (tendsto_rescaledNorm_limitNorm U ht (isExponentiallyBounded_add ht hx hy))
    ((tendsto_rescaledNorm_limitNorm U ht hx).max (tendsto_rescaledNorm_limitNorm U ht hy)) (Eventually.of_forall fun n => rescaledNorm_add_le ht x y n)

lemma limitNorm_nonneg (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) : 0 ≤ limitNorm t U x :=
  ge_of_tendsto (tendsto_rescaledNorm_limitNorm U ht hx) (Eventually.of_forall fun n => rescaledNorm_nonneg x n)

lemma limitNorm_one (ht : ∀ n, 0 < t n) : limitNorm t U (1 : ∀ n, H n) = 1 :=
  limitNorm_eq_of_tendsto U ht isExponentiallyBounded_one (tendsto_const_nhds.congr fun n => by simp [rescaledNorm])

lemma limitNorm_zero (ht : ∀ n, 0 < t n) : limitNorm t U (0 : ∀ n, H n) = 0 :=
  limitNorm_eq_of_tendsto U ht isExponentiallyBounded_zero (tendsto_const_nhds.congr fun n => by
    simp only [rescaledNorm, Pi.zero_apply, norm_zero]
    rw [Real.zero_rpow (by have := ht n; positivity)])

lemma limitNorm_neg (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) : limitNorm t U (-x) = limitNorm t U x :=
  limitNorm_eq_of_tendsto U ht (isExponentiallyBounded_neg hx) ((tendsto_rescaledNorm_limitNorm U ht hx).congr fun n => by simp [rescaledNorm])

lemma limitNorm_congr (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y)
    (h : ∀ᶠ n in (U : Filter ℕ), x n = y n) : limitNorm t U x = limitNorm t U y :=
  (limitNorm_eq_of_tendsto U ht hy ((tendsto_rescaledNorm_limitNorm U ht hx).congr' (h.mono fun n hn => by simp only [rescaledNorm, hn]))).symm

end Desingularization.PowerSeriesHomomorphisms.AsymptoticCone
