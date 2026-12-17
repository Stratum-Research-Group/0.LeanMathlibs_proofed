import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPower
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair

theorem lt_iff_lt_of_max_eq {a b e T : ℝ} (h : max a e = max b e) (he : e < T) : a < T ↔ b < T := by
  constructor
  · intro ha
    have h2 : max b e < T := by rw [← h]; exact max_lt ha he
    exact lt_of_le_of_lt (le_max_left _ _) h2
  · intro hb
    have h2 : max a e < T := by rw [h]; exact max_lt hb he
    exact lt_of_le_of_lt (le_max_left _ _) h2

theorem prod_lt_pow_card {ι : Type*} (s : Finset ι) (x : ι → ℝ) (B : ℝ) (h0 : ∀ i, 0 ≤ x i) (hle : ∀ i ∈ s, x i ≤ B)
    (k : ι) (hks : k ∈ s) (hk : x k < B) : ∏ i ∈ s, x i < B ^ s.card := by
  classical
  have hB : 0 < B := lt_of_le_of_lt (h0 k) hk
  rw [← Finset.mul_prod_erase s x hks, ← Finset.card_erase_add_one hks, pow_succ']
  have h1 : ∏ i ∈ s.erase k, x i ≤ B ^ (s.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i hi => hle i (Finset.mem_of_mem_erase hi))
  calc x k * ∏ i ∈ s.erase k, x i ≤ x k * B ^ (s.erase k).card := mul_le_mul_of_nonneg_left h1 (h0 k)
    _ < B * B ^ (s.erase k).card := mul_lt_mul_of_pos_right hk (pow_pos hB _)

theorem prod_le_pow_card {ι : Type*} (s : Finset ι) (x : ι → ℝ) (B : ℝ) (h0 : ∀ i, 0 ≤ x i) (hle : ∀ i ∈ s, x i ≤ B) :
    ∏ i ∈ s, x i ≤ B ^ s.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => h0 i) hle

theorem pow_card_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hle : ∀ i ∈ s, B ≤ x i) :
    B ^ s.card ≤ ∏ i ∈ s, x i := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hB) hle

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair
