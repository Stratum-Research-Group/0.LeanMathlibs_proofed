import Desingularization.SemistableReduction.PthRootSeries.ArcOverconvergence
import Desingularization.CompleteValuedFields.EvalTsum

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {P : Type u} [NormedField P]

theorem completeSpace_of_sphericallyComplete (h : Desingularization.AbsorbingWords.SphericallyComplete P) : CompleteSpace P := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  obtain ⟨b, hb0, hb, hbt⟩ := cauchySeq_iff_le_tendsto_0.1 hx
  obtain ⟨y, hy⟩ := h (Set.range fun n => (x n, b n)) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨n', rfl⟩
    refine ⟨x (max n n'), ?_, ?_⟩
    · rw [Metric.mem_closedBall]; exact hb _ _ _ (le_max_left _ _) le_rfl
    · rw [Metric.mem_closedBall]; exact hb _ _ _ (le_max_right _ _) le_rfl)
  refine ⟨y, ?_⟩
  have hd : ∀ n, dist (x n) y ≤ b n := by
    intro n
    have := Set.mem_iInter₂.1 hy (x n, b n) ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_comm] at this; exact this
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) hd hbt)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def WeightedCoeffBound (r : ℝ) (f : PowerSeries P) (B : ℝ) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ B

def WeightedCoeffBoundUpToDegree (r : ℝ) (d : ℕ) (f : PowerSeries P) (B : ℝ) : Prop :=
  ∀ n, n ≤ d → ‖PowerSeries.coeff n f‖ * r ^ n ≤ B

lemma WeightedCoeffBound.weightedCoeffBoundUpToDegree {r B : ℝ} {f : PowerSeries P} (h : WeightedCoeffBound r f B) (d : ℕ) : WeightedCoeffBoundUpToDegree r d f B := fun n _ => h n

lemma WeightedCoeffBound.mono {r B B' : ℝ} {f : PowerSeries P} (h : WeightedCoeffBound r f B) (hB : B ≤ B') : WeightedCoeffBound r f B' :=
  fun n => (h n).trans hB

lemma weightedCoeffBound_zero (r : ℝ) {B : ℝ} (hB : 0 ≤ B) : WeightedCoeffBound r (0 : PowerSeries P) B := fun n => by simpa using hB

lemma weightedCoeffBound_add {r B : ℝ} {f g : PowerSeries P} (hf : WeightedCoeffBound r f B) (hg : WeightedCoeffBound r g B) (hr : 0 ≤ r) :
    WeightedCoeffBound r (f + g) B := fun n => by
  rw [map_add]
  calc ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * r ^ n
      ≤ max ‖PowerSeries.coeff n f‖ ‖PowerSeries.coeff n g‖ * r ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr _)
    _ ≤ B := by rw [max_mul_of_nonneg _ _ (pow_nonneg hr _)]; exact max_le (hf n) (hg n)

lemma weightedCoeffBound_neg {r B : ℝ} {f : PowerSeries P} (hf : WeightedCoeffBound r f B) : WeightedCoeffBound r (-f) B := fun n => by
  rw [map_neg, norm_neg]; exact hf n

lemma weightedCoeffBoundUpToDegree_add {r B : ℝ} {d : ℕ} {f g : PowerSeries P} (hf : WeightedCoeffBoundUpToDegree r d f B) (hg : WeightedCoeffBoundUpToDegree r d g B)
    (hr : 0 ≤ r) : WeightedCoeffBoundUpToDegree r d (f + g) B := fun n hn => by
  rw [map_add]
  calc ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * r ^ n
      ≤ max ‖PowerSeries.coeff n f‖ ‖PowerSeries.coeff n g‖ * r ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr _)
    _ ≤ B := by rw [max_mul_of_nonneg _ _ (pow_nonneg hr _)]; exact max_le (hf n hn) (hg n hn)

lemma weightedCoeffBoundUpToDegree_neg {r B : ℝ} {d : ℕ} {f : PowerSeries P} (hf : WeightedCoeffBoundUpToDegree r d f B) : WeightedCoeffBoundUpToDegree r d (-f) B :=
  fun n hn => by rw [map_neg, norm_neg]; exact hf n hn

lemma weightedCoeffBound_sum {ι : Type*} (s : Finset ι) {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (f : ι → PowerSeries P)
    (h : ∀ i ∈ s, WeightedCoeffBound r (f i) B) : WeightedCoeffBound r (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBound_zero r hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffBound_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hr

lemma weightedCoeffBoundUpToDegree_sum {ι : Type*} (s : Finset ι) {r B : ℝ} {d : ℕ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (f : ι → PowerSeries P) (h : ∀ i ∈ s, WeightedCoeffBoundUpToDegree r d (f i) B) : WeightedCoeffBoundUpToDegree r d (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n _; simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffBoundUpToDegree_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hr

lemma weightedCoeffBoundUpToDegree_mul {r A B : ℝ} {d : ℕ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : PowerSeries P}
    (hf : WeightedCoeffBound r f A) (hg : WeightedCoeffBoundUpToDegree r d g B) : WeightedCoeffBoundUpToDegree r d (f * g) (A * B) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  have hrn : 0 < r ^ n := pow_pos hr n
  rw [← le_div_iff₀ hrn]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg hA hB) hrn.le)
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ hrn, norm_mul, ← hx, pow_add]
  have h1 := hf x.1
  have h2 := hg x.2 (by omega)
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ * (r ^ x.1 * r ^ x.2)
      = (‖PowerSeries.coeff x.1 f‖ * r ^ x.1) * (‖PowerSeries.coeff x.2 g‖ * r ^ x.2) := by ring
    _ ≤ A * B := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) hA

lemma weightedCoeffBound_mul {r A B : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : PowerSeries P}
    (hf : WeightedCoeffBound r f A) (hg : WeightedCoeffBound r g B) : WeightedCoeffBound r (f * g) (A * B) := fun n =>
  weightedCoeffBoundUpToDegree_mul hr hA hB hf (hg.weightedCoeffBoundUpToDegree n) n le_rfl

lemma weightedCoeffBound_one {r : ℝ} : WeightedCoeffBound r (1 : PowerSeries P) 1 := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffBound_C {r : ℝ} (c : P) : WeightedCoeffBound r (PowerSeries.C c) ‖c‖ := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffBound_pow {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) {f : PowerSeries P} (hf : WeightedCoeffBound r f A) (k : ℕ) :
    WeightedCoeffBound r (f ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using weightedCoeffBound_one
  | succ k ih => rw [pow_succ, pow_succ]; exact weightedCoeffBound_mul hr (pow_nonneg hA _) hA ih hf

lemma weightedCoeffBound_prod {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 < r) (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (f : ι → PowerSeries P) (h : ∀ i ∈ s, WeightedCoeffBound r (f i) (A i)) : WeightedCoeffBound r (∏ i ∈ s, f i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBound_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact weightedCoeffBound_mul hr (hA a) (Finset.prod_nonneg fun i _ => hA i) (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
