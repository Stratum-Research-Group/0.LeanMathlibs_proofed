import Desingularization.LogResolution.OrthonormalPBasis.TensorSpectrum
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

section
variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb) {n m : ℕ}
  (tay : Kb →+* MvPowerSeries (Fin n) Kb) (M : Matrix (Fin m) (Fin m) Kb)

noncomputable def tensorEntryCoeff (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.1 (tay (M a c)) ⊗ₜ[Kc] coeff q.2 (tay (M⁻¹ c l))

noncomputable def tensorEntryCoeffSwap (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.2 (tay (M⁻¹ c l)) ⊗ₜ[Kc] coeff q.1 (tay (M a c))

theorem tensorProductMap_tensorEntryCoeff {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    tensorProductMap Kc ι₁ ι₂ h (tensorEntryCoeff Kc tay M a l I) = coeff I (taylorMatrixQuotientEntry tay ι₁ ι₂ M a l) := by
  simp only [tensorEntryCoeff, taylorMatrixQuotientEntry, map_sum, tensorProductMap_tmul, coeff_mul, coeff_map]

theorem tensorProductMap_tensorEntryCoeffSwap {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    tensorProductMap Kc ι₁ ι₂ h (tensorEntryCoeffSwap Kc tay M a l I) = coeff I (taylorMatrixQuotientEntry tay ι₂ ι₁ M a l) := by
  simp only [tensorEntryCoeffSwap, taylorMatrixQuotientEntry, map_sum, tensorProductMap_tmul, coeff_mul, coeff_map]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem sum_le_of_mem_tensorSpectrum {x : Kb ⊗[Kc] Kb → ℝ} (hx : x ∈ tensorSpectrum Kc Kb Kb) {ι : Type*} (s : Finset ι)
    (f : ι → Kb ⊗[Kc] Kb) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, x (f i) ≤ C) : x (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, TowerConnectedness.apply_zero_of_mem_tensorSpectrum hx]; exact hC
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (TowerConnectedness.apply_add_le_max_of_mem_tensorSpectrum hx _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

noncomputable def entryNormBound (M : Matrix (Fin m) (Fin m) Kb) : ℝ := 1 + ∑ a, ∑ c, ‖M a c‖

theorem norm_apply_le_entryNormBound (M : Matrix (Fin m) (Fin m) Kb) (a c) : ‖M a c‖ ≤ entryNormBound M := by
  have h1 : ‖M a c‖ ≤ ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun c => ‖M a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
  have h2 : ∑ c, ‖M a c‖ ≤ ∑ a, ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun a => ∑ c, ‖M a c‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  unfold entryNormBound; linarith

theorem one_le_entryNormBound (M : Matrix (Fin m) (Fin m) Kb) : 1 ≤ entryNormBound M := by
  unfold entryNormBound
  have : 0 ≤ ∑ a, ∑ c, ‖M a c‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem tensorEntryCoeff_le_entryNormBound_mul (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖) {x : Kb ⊗[Kc] Kb → ℝ}
    (hx : x ∈ tensorSpectrum Kc Kb Kb) (a l I) :
    x (tensorEntryCoeff Kc tay M a l I) ≤ entryNormBound M * entryNormBound M⁻¹ ∧ x (tensorEntryCoeffSwap Kc tay M a l I) ≤ entryNormBound M * entryNormBound M⁻¹ := by
  have h0 : 0 ≤ entryNormBound M * entryNormBound M⁻¹ := mul_nonneg (by linarith [one_le_entryNormBound M]) (by linarith [one_le_entryNormBound M⁻¹])
  unfold tensorEntryCoeff tensorEntryCoeffSwap
  constructor
  · refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx]
    exact mul_le_mul ((htay _ _).trans (norm_apply_le_entryNormBound M a c)) ((htay _ _).trans (norm_apply_le_entryNormBound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_entryNormBound M])
  · refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, mul_comm]
    exact mul_le_mul ((htay _ _).trans (norm_apply_le_entryNormBound M a c)) ((htay _ _).trans (norm_apply_le_entryNormBound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_entryNormBound M])

def WeightedTensorCoeffBounded (x : Kb ⊗[Kc] Kb → ℝ) (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), x (tensorEntryCoeff Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β ∧
    x (tensorEntryCoeffSwap Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β

theorem weightedTensorCoeffBounded_iff {Ω : Type u} [NormedField Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (x : Kb ⊗[Kc] Kb → ℝ) (hx : ∀ t, x t = ‖tensorProductMap Kc ι₁ ι₂ h t‖) (μ β : ℝ) :
    WeightedTensorCoeffBounded Kc tay M x μ β ↔ WeightedCoeffBounded tay ι₁ ι₂ M μ β := by
  unfold WeightedTensorCoeffBounded WeightedCoeffBounded
  simp only [hx, tensorProductMap_tensorEntryCoeff, tensorProductMap_tensorEntryCoeffSwap]

end

theorem mul_exp_pow_le_interpolate {y B μ q K : ℝ} (hy0 : 0 ≤ y) (hyB : y ≤ B) (hB : 1 ≤ B) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (d : ℕ) (h : y * Real.exp (-μ) ^ d ≤ Real.exp K) :
    y * Real.exp (-(q * μ)) ^ d ≤ Real.exp (q * K + (1 - q) * Real.log B) := by
  set E := Real.exp (-μ) ^ d with hE
  have hE0 : 0 ≤ E := by positivity
  have e1 : Real.exp (-(q * μ)) ^ d = E ^ q := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_mul]; ring_nf
  have e2 : y = y ^ q * y ^ (1 - q) := by
    rw [← Real.rpow_add' hy0 (by norm_num : q + (1 - q) ≠ 0)]; simp
  have hB0 : 0 < B := by linarith
  calc y * Real.exp (-(q * μ)) ^ d = (y * E) ^ q * y ^ (1 - q) := by
        rw [e1, Real.mul_rpow hy0 hE0]; nth_rewrite 1 [e2]; ring
    _ ≤ Real.exp K ^ q * B ^ (1 - q) := by
        apply mul_le_mul (Real.rpow_le_rpow (by positivity) h hq0)
          (Real.rpow_le_rpow hy0 hyB (by linarith)) (by positivity) (by positivity)
    _ = Real.exp (q * K + (1 - q) * Real.log B) := by
        rw [← Real.exp_mul, Real.rpow_def_of_pos hB0, ← Real.exp_add]; ring_nf

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor
