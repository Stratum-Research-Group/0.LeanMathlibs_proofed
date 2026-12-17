import Desingularization.LogResolution.ContractionFlows.OverconvergentFlowOfUnitArc
import Desingularization.CompleteValuedFields.EvalTsum
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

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

def WeightedCoeffBounded (r : ℝ) (f : PowerSeries P) (B : ℝ) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ B

def WeightedCoeffBoundedUpTo (r : ℝ) (d : ℕ) (f : PowerSeries P) (B : ℝ) : Prop :=
  ∀ n, n ≤ d → ‖PowerSeries.coeff n f‖ * r ^ n ≤ B

lemma WeightedCoeffBounded.weightedCoeffBoundedUpTo {r B : ℝ} {f : PowerSeries P} (h : WeightedCoeffBounded r f B) (d : ℕ) : WeightedCoeffBoundedUpTo r d f B := fun n _ => h n

lemma WeightedCoeffBounded.mono {r B B' : ℝ} {f : PowerSeries P} (h : WeightedCoeffBounded r f B) (hB : B ≤ B') : WeightedCoeffBounded r f B' :=
  fun n => (h n).trans hB

lemma weightedCoeffBounded_zero (r : ℝ) {B : ℝ} (hB : 0 ≤ B) : WeightedCoeffBounded r (0 : PowerSeries P) B := fun n => by simpa using hB

lemma weightedCoeffBounded_add {r B : ℝ} {f g : PowerSeries P} (hf : WeightedCoeffBounded r f B) (hg : WeightedCoeffBounded r g B) (hr : 0 ≤ r) :
    WeightedCoeffBounded r (f + g) B := fun n => by
  rw [map_add]
  calc ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * r ^ n
      ≤ max ‖PowerSeries.coeff n f‖ ‖PowerSeries.coeff n g‖ * r ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr _)
    _ ≤ B := by rw [max_mul_of_nonneg _ _ (pow_nonneg hr _)]; exact max_le (hf n) (hg n)

lemma weightedCoeffBounded_neg {r B : ℝ} {f : PowerSeries P} (hf : WeightedCoeffBounded r f B) : WeightedCoeffBounded r (-f) B := fun n => by
  rw [map_neg, norm_neg]; exact hf n

lemma weightedCoeffBoundedUpTo_add {r B : ℝ} {d : ℕ} {f g : PowerSeries P} (hf : WeightedCoeffBoundedUpTo r d f B) (hg : WeightedCoeffBoundedUpTo r d g B)
    (hr : 0 ≤ r) : WeightedCoeffBoundedUpTo r d (f + g) B := fun n hn => by
  rw [map_add]
  calc ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * r ^ n
      ≤ max ‖PowerSeries.coeff n f‖ ‖PowerSeries.coeff n g‖ * r ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr _)
    _ ≤ B := by rw [max_mul_of_nonneg _ _ (pow_nonneg hr _)]; exact max_le (hf n hn) (hg n hn)

lemma weightedCoeffBoundedUpTo_neg {r B : ℝ} {d : ℕ} {f : PowerSeries P} (hf : WeightedCoeffBoundedUpTo r d f B) : WeightedCoeffBoundedUpTo r d (-f) B :=
  fun n hn => by rw [map_neg, norm_neg]; exact hf n hn

lemma weightedCoeffBounded_sum {ι : Type*} (s : Finset ι) {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (f : ι → PowerSeries P)
    (h : ∀ i ∈ s, WeightedCoeffBounded r (f i) B) : WeightedCoeffBounded r (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBounded_zero r hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffBounded_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hr

lemma weightedCoeffBoundedUpTo_sum {ι : Type*} (s : Finset ι) {r B : ℝ} {d : ℕ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (f : ι → PowerSeries P) (h : ∀ i ∈ s, WeightedCoeffBoundedUpTo r d (f i) B) : WeightedCoeffBoundedUpTo r d (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n _; simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffBoundedUpTo_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hr

lemma weightedCoeffBoundedUpTo_mul {r A B : ℝ} {d : ℕ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : PowerSeries P}
    (hf : WeightedCoeffBounded r f A) (hg : WeightedCoeffBoundedUpTo r d g B) : WeightedCoeffBoundedUpTo r d (f * g) (A * B) := by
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

lemma weightedCoeffBounded_mul {r A B : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : PowerSeries P}
    (hf : WeightedCoeffBounded r f A) (hg : WeightedCoeffBounded r g B) : WeightedCoeffBounded r (f * g) (A * B) := fun n =>
  weightedCoeffBoundedUpTo_mul hr hA hB hf (hg.weightedCoeffBoundedUpTo n) n le_rfl

lemma weightedCoeffBounded_one {r : ℝ} : WeightedCoeffBounded r (1 : PowerSeries P) 1 := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffBounded_C {r : ℝ} (c : P) : WeightedCoeffBounded r (PowerSeries.C c) ‖c‖ := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffBounded_pow {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) {f : PowerSeries P} (hf : WeightedCoeffBounded r f A) (k : ℕ) :
    WeightedCoeffBounded r (f ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using weightedCoeffBounded_one
  | succ k ih => rw [pow_succ, pow_succ]; exact weightedCoeffBounded_mul hr (pow_nonneg hA _) hA ih hf

lemma weightedCoeffBounded_prod {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 < r) (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (f : ι → PowerSeries P) (h : ∀ i ∈ s, WeightedCoeffBounded r (f i) (A i)) : WeightedCoeffBounded r (∏ i ∈ s, f i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBounded_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact weightedCoeffBounded_mul hr (hA a) (Finset.prod_nonneg fun i _ => hA i) (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
