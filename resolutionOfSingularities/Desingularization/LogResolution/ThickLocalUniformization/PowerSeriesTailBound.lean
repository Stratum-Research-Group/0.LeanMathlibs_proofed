import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
open Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {n : ℕ}

noncomputable def constExponent (n M : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => M

noncomputable def box (n M : ℕ) : Finset (Fin n →₀ ℕ) := by classical exact Finset.Icc 0 (constExponent n M)

theorem mem_box_iff {M : ℕ} {d : Fin n →₀ ℕ} : d ∈ box n M ↔ ∀ i, d i ≤ M := by
  classical
  unfold box
  rw [Finset.mem_Icc]
  exact ⟨fun h i => h.2 i, fun h => ⟨bot_le, fun i => h i⟩⟩

theorem tendsto_box_atTop (n : ℕ) : Tendsto (box n) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun M M' h d hd => ?_) fun d => ⟨∑ i, d i, ?_⟩
  · exact mem_box_iff.2 fun i => (mem_box_iff.1 hd i).trans h
  · exact mem_box_iff.2 fun i =>
      Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem summable_of_norm_le_mul_pow_degree {θ C : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (f : (Fin n →₀ ℕ) → Ω)
    (hf : ∀ d, ‖f d‖ ≤ C * θ ^ (∑ i, d i)) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have h : Tendsto (fun d : Fin n →₀ ℕ => C * θ ^ (∑ b, d b)) cofinite (𝓝 (C * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp
      (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.tendsto_sum_degree_cofinite_atTop n)).const_mul C
  rw [mul_zero] at h
  exact squeeze_zero_norm hf h

theorem norm_prod_pow_le_pow_sum {θ : ℝ} (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ ≤ θ) (d : Fin n →₀ ℕ) :
    ‖∏ i, z i ^ d i‖ ≤ θ ^ (∑ i, d i) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _

theorem summable_mul_prod_pow_of_norm_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (c : (Fin n →₀ ℕ) → Ω) (hc : ∀ d, ‖c d‖ ≤ 1)
    (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ ≤ θ) : Summable fun d => c d * ∏ i, z i ^ d i :=
  summable_of_norm_le_mul_pow_degree (C := 1) h0 h1 _ fun d => by
    rw [norm_mul]; exact mul_le_mul (hc d) (norm_prod_pow_le_pow_sum z hz d) (norm_nonneg _) zero_le_one

theorem summable_coeff_mul_prod_pow_sub_single {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (c : (Fin n →₀ ℕ) → Ω) (hc : ∀ d, ‖c d‖ ≤ 1)
    (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ ≤ θ) (i : Fin n) :
    Summable fun d : Fin n →₀ ℕ => (c d * (d i : Ω)) * ∏ i', z i' ^ ((d - Finsupp.single i 1 : Fin n →₀ ℕ) i') := by
  refine summable_of_norm_le_mul_pow_degree (C := θ⁻¹) h0.le h1 _ fun d => ?_
  have h2 : ‖c d * (d i : Ω)‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (hc d) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one Ω _)
  have h3 := norm_prod_pow_le_pow_sum z hz (d - Finsupp.single i 1)
  have h4 : ∑ b, d b ≤ (∑ b, (d - Finsupp.single i 1 : Fin n →₀ ℕ) b) + 1 := by
    have : ∑ b, (Finsupp.single i 1 : Fin n →₀ ℕ) b = 1 := by
      classical simp [Finsupp.single_apply]
    have h6 : ∑ b, d b ≤
        ∑ b, ((d - Finsupp.single i 1 : Fin n →₀ ℕ) b + (Finsupp.single i 1 : Fin n →₀ ℕ) b) :=
      Finset.sum_le_sum fun b _ => by rw [Finsupp.tsub_apply]; omega
    rwa [Finset.sum_add_distrib, this] at h6
  have h5 : θ ^ ((∑ b, (d - Finsupp.single i 1 : Fin n →₀ ℕ) b) + 1) ≤ θ ^ (∑ b, d b) :=
    pow_le_pow_of_le_one h0.le h1.le h4
  rw [norm_mul]
  calc _ ≤ 1 * θ ^ (∑ b, (d - Finsupp.single i 1 : Fin n →₀ ℕ) b) :=
        mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
    _ = θ⁻¹ * θ ^ ((∑ b, (d - Finsupp.single i 1 : Fin n →₀ ℕ) b) + 1) := by
        rw [pow_succ, one_mul, mul_comm θ⁻¹, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 h0.le)

def IsChosenExceedingIndex (M : ℕ) (d : Fin n →₀ ℕ) (i : Fin n) : Prop :=
  ∃ h : ∃ j, M < d j, Classical.choose h = i

theorem IsChosenExceedingIndex.lt_apply {M : ℕ} {d : Fin n →₀ ℕ} {i : Fin n} (h : IsChosenExceedingIndex M d i) : M < d i := by
  obtain ⟨h, rfl⟩ := h; exact Classical.choose_spec h

open Classical in
noncomputable def tailSeries {κ : Type*} [Zero κ] (M : ℕ) (φ : (Fin n →₀ ℕ) → κ) (i : Fin n) : (Fin n →₀ ℕ) → κ :=
  fun e => if IsChosenExceedingIndex M (e + Finsupp.single i (M + 1)) i then φ (e + Finsupp.single i (M + 1)) else 0

theorem tsum_eq_sum_box_add_tailSeries {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (c : (Fin n →₀ ℕ) → Ω) (hc : ∀ d, ‖c d‖ ≤ 1)
    (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ ≤ θ) (M : ℕ) :
    ∑' d, c d * ∏ i, z i ^ d i =
      ∑ d ∈ box n M, c d * ∏ i, z i ^ d i + ∑ i, z i ^ (M + 1) * ∑' e, tailSeries M c i e * ∏ j, z j ^ e j := by
  classical
  set f : (Fin n →₀ ℕ) → Ω := fun d => c d * ∏ i, z i ^ d i with hf
  let g : Fin n → (Fin n →₀ ℕ) → Ω := fun i d => if IsChosenExceedingIndex M d i then f d else 0
  have hfs : Summable f := summable_mul_prod_pow_of_norm_le h0 h1 c hc z hz
  have hgs : ∀ i, Summable (g i) := fun i =>
    summable_of_norm_le_mul_pow_degree (C := 1) h0 h1 _ fun d => by
      simp only [g]; split_ifs
      · rw [hf]; simp only; rw [norm_mul]
        exact mul_le_mul (hc d) (norm_prod_pow_le_pow_sum z hz d) (norm_nonneg _) zero_le_one
      · simp only [norm_zero]; positivity
  have hsplit : ∀ d, f d = (if d ∈ box n M then f d else 0) + ∑ i, g i d := fun d => by
    by_cases hd : d ∈ box n M
    · rw [if_pos hd, Finset.sum_eq_zero, add_zero]
      intro i _
      exact if_neg fun h => absurd (mem_box_iff.1 hd i) (not_le.2 h.lt_apply)
    · have h : ∃ j, M < d j := by
        by_contra h; push Not at h; exact hd (mem_box_iff.2 h)
      rw [if_neg hd, zero_add, Finset.sum_eq_single (Classical.choose h)]
      · exact (if_pos ⟨h, rfl⟩).symm
      · intro i _ hi; exact if_neg fun ⟨_, h'⟩ => hi h'.symm
      · simp
  have hb : HasSum (fun d => if d ∈ box n M then f d else 0) (∑ d ∈ box n M, f d) := by
    have := hasSum_sum_of_ne_finset_zero (f := fun d => if d ∈ box n M then f d else 0) (s := box n M)
      (fun d hd => if_neg hd) (L := SummationFilter.unconditional _)
    rwa [Finset.sum_congr rfl fun d hd => if_pos hd] at this
  have hall : HasSum f (∑ d ∈ box n M, f d + ∑ i, ∑' d, g i d) := by
    have := hb.add (hasSum_sum (s := Finset.univ) fun i _ => (hgs i).hasSum)
    rwa [← funext hsplit] at this
  rw [hall.tsum_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinj : Function.Injective fun e : Fin n →₀ ℕ => e + Finsupp.single i (M + 1) :=
    add_left_injective _
  rw [← hinj.tsum_eq (f := g i), ← tsum_mul_left]
  · refine tsum_congr fun e => ?_
    simp only [g, tailSeries, hf]
    split_ifs
    · have : ∏ j, z j ^ (e + Finsupp.single i (M + 1) : Fin n →₀ ℕ) j =
          z i ^ (M + 1) * ∏ j, z j ^ e j := by
        have e2 : ∏ j, z j ^ (Finsupp.single i (M + 1) : Fin n →₀ ℕ) j = z i ^ (M + 1) := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro b _ hb; simp [Finsupp.single_apply, hb.symm]
          · simp
        rw [← e2, mul_comm, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [Finsupp.add_apply, pow_add]
      rw [this]; ring
    · simp
  · intro d hd
    have hp : IsChosenExceedingIndex M d i := by
      by_contra h; exact hd (if_neg h)
    refine ⟨d - Finsupp.single i (M + 1), ?_⟩
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hp.lt_apply)

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
