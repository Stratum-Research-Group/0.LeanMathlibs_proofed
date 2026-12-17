import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
open scoped NNReal
open Submodule

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

variable {F : Type*} [Field F] {v : Valuation F ℝ≥0} {K : Subfield F}

def IsOrthogonal (v : Valuation F ℝ≥0) (K : Subfield F) (θ : ℝ≥0) {r : ℕ} (z : Fin r → F) : Prop :=
  ∀ (c : Fin r → K) (i : Fin r), θ * v (c i : F) ≤ v (∑ j, c j • z j)

theorem valuation_sum_smul_le {r : ℕ} {z : Fin r → F} (hz1 : ∀ i, v (z i) ≤ 1) (c : Fin r → F) {ε : ℝ≥0}
    (hc : ∀ i, v (c i) < ε) (hε : 0 < ε) : v (∑ j, c j * z j) < ε := by
  refine v.map_sum_lt hε.ne' fun j _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hz1 j)) (hc j)

theorem IsOrthogonal.isClosed {θ : ℝ≥0} {r : ℕ} {z : Fin r → F} (hθ : 0 < θ) (hz : IsOrthogonal v K θ z) (hz1 : ∀ i, v (z i) ≤ 1)
    (hc : PositiveCharacteristic.IsCompleteValuation v) (hcl : ∀ x, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ K, v (x - y) < ε) → x ∈ K) {y : F}
    (hy : ∀ ε : ℝ≥0, 0 < ε → ∃ s ∈ span K (Set.range z), v (y - s) < ε) : y ∈ span K (Set.range z) := by
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ≥0) < 1 := by
    rw [div_lt_one (by norm_num)]; norm_num
  choose s hs hys using fun j : ℕ => hy ((1 / 2) ^ j) (pow_pos hhalf j)
  choose c hcs using fun j : ℕ => (mem_span_range_iff_exists_fun K).1 (hs j)
  have hss : ∀ N m n, N ≤ m → N ≤ n → v (s m - s n) < (1 / 2) ^ N := by
    intro N m n hm hn
    have : s m - s n = (y - s n) - (y - s m) := by ring
    rw [this]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le (hys n) (pow_le_pow_of_le_one zero_le hhalf1.le hn)
    · exact lt_of_lt_of_le (hys m) (pow_le_pow_of_le_one zero_le hhalf1.le hm)
  have hcau : ∀ i : Fin r, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, v ((c m i : F) - (c n i : F)) < ε := by
    intro i ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos hθ hε) hhalf1
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hz (fun j => c m j - c n j) i
    have h2 : ∑ j, (c m j - c n j) • z j = s m - s n := by
      rw [← hcs m, ← hcs n, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => sub_smul _ _ _
    rw [h2] at h1
    have h3 := lt_of_le_of_lt h1 ((hss N m n hm hn).trans hN)
    exact lt_of_mul_lt_mul_left (by simpa using h3) zero_le
  choose b hb using fun i => hc (fun j => (c j i : F)) (hcau i)
  have hbK : ∀ i, b i ∈ K := fun i => hcl _ fun ε hε => by
    obtain ⟨N, hN⟩ := hb i ε hε
    exact ⟨c N i, (c N i).2, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  have hfin : y = ∑ j, (⟨b j, hbK j⟩ : K) • z j := by
    rw [← sub_eq_zero, ← map_eq_zero v]
    by_contra hne
    have hε : 0 < v (y - ∑ j, (⟨b j, hbK j⟩ : K) • z j) := pos_iff_ne_zero.2 hne
    set ε := v (y - ∑ j, (⟨b j, hbK j⟩ : K) • z j) with hεdef
    choose N hN using fun i => hb i ε hε
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε hhalf1
    let M := max N₀ (Finset.univ.sup N)
    have h1 : v (y - s M) < ε :=
      lt_of_lt_of_le (hys M) ((pow_le_pow_of_le_one zero_le hhalf1.le (le_max_left _ _)).trans hN₀.le)
    have h2 : v (∑ j, ((c M j : F) - b j) * z j) < ε :=
      valuation_sum_smul_le hz1 _ (fun i => hN i M ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))) hε
    have h3 : y - ∑ j, (⟨b j, hbK j⟩ : K) • z j = (y - s M) + ∑ j, ((c M j : F) - b j) * z j := by
      rw [← hcs M, sub_add, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Subfield.smul_def, smul_eq_mul]
      ring
    have h4 : ε < ε := by
      conv_lhs => rw [hεdef, h3]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt h1 h2)
    exact lt_irrefl _ h4
  rw [hfin]
  exact (mem_span_range_iff_exists_fun K).2 ⟨_, rfl⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
