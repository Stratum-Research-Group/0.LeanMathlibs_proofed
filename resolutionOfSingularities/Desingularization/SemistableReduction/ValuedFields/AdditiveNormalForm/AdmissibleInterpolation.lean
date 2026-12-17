import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TensorPairing
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

section
variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb) {n m : ℕ}
  (tay : Kb →+* MvPowerSeries (Fin n) Kb) (M : Matrix (Fin m) (Fin m) Kb)

noncomputable def numTerms (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.1 (tay (M a c)) ⊗ₜ[Kc] coeff q.2 (tay (M⁻¹ c l))

noncomputable def numTermsBelow (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.2 (tay (M⁻¹ c l)) ⊗ₜ[Kc] coeff q.1 (tay (M a c))

theorem pairing_apply_norm {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    leftPairing Kc ι₁ ι₂ h (numTerms Kc tay M a l I) = coeff I (IsNonsingular tay ι₁ ι₂ M a l) := by
  simp only [numTerms, IsNonsingular, map_sum, pairing_tmul, coeff_mul, coeff_map]

theorem pairing_apply_norm_symm {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    leftPairing Kc ι₁ ι₂ h (numTermsBelow Kc tay M a l I) = coeff I (IsNonsingular tay ι₂ ι₁ M a l) := by
  simp only [numTermsBelow, IsNonsingular, map_sum, pairing_tmul, coeff_mul, coeff_map]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem coord_sum_le {x : Kb ⊗[Kc] Kb → ℝ} (hx : x ∈ specPair Kc Kb Kb) {ι : Type*} (s : Finset ι)
    (f : ι → Kb ⊗[Kc] Kb) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, x (f i) ≤ C) : x (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, TowerConnectedness.spectralNorm_zero hx]; exact hC
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (TowerConnectedness.spectralNorm_add hx _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

noncomputable def bound (M : Matrix (Fin m) (Fin m) Kb) : ℝ := 1 + ∑ a, ∑ c, ‖M a c‖

theorem le_bound (M : Matrix (Fin m) (Fin m) Kb) (a c) : ‖M a c‖ ≤ bound M := by
  have h1 : ‖M a c‖ ≤ ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun c => ‖M a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
  have h2 : ∑ c, ‖M a c‖ ≤ ∑ a, ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun a => ∑ c, ‖M a c‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  unfold bound; linarith

theorem one_le_bound (M : Matrix (Fin m) (Fin m) Kb) : 1 ≤ bound M := by
  unfold bound
  have : 0 ≤ ∑ a, ∑ c, ‖M a c‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem norm_coord_le (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖) {x : Kb ⊗[Kc] Kb → ℝ}
    (hx : x ∈ specPair Kc Kb Kb) (a l I) :
    x (numTerms Kc tay M a l I) ≤ bound M * bound M⁻¹ ∧ x (numTermsBelow Kc tay M a l I) ≤ bound M * bound M⁻¹ := by
  have h0 : 0 ≤ bound M * bound M⁻¹ := mul_nonneg (by linarith [one_le_bound M]) (by linarith [one_le_bound M⁻¹])
  unfold numTerms numTermsBelow
  constructor
  · refine coord_sum_le Kc hx _ _ h0 fun c _ => coord_sum_le Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.spectralNorm_tmul hx]
    exact mul_le_mul ((htay _ _).trans (le_bound M a c)) ((htay _ _).trans (le_bound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_bound M])
  · refine coord_sum_le Kc hx _ _ h0 fun c _ => coord_sum_le Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.spectralNorm_tmul hx, mul_comm]
    exact mul_le_mul ((htay _ _).trans (le_bound M a c)) ((htay _ _).trans (le_bound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_bound M])

def IsAdmissibleAt (x : Kb ⊗[Kc] Kb → ℝ) (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), x (numTerms Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β ∧
    x (numTermsBelow Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β

theorem admissible_iff {Ω : Type u} [NormedField Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (x : Kb ⊗[Kc] Kb → ℝ) (hx : ∀ t, x t = ‖leftPairing Kc ι₁ ι₂ h t‖) (μ β : ℝ) :
    IsAdmissibleAt Kc tay M x μ β ↔ IsAdmissible tay ι₁ ι₂ M μ β := by
  unfold IsAdmissibleAt IsAdmissible
  simp only [hx, pairing_apply_norm, pairing_apply_norm_symm]

end

theorem exists_interpolation {y B μ q K : ℝ} (hy0 : 0 ≤ y) (hyB : y ≤ B) (hB : 1 ≤ B) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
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

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
