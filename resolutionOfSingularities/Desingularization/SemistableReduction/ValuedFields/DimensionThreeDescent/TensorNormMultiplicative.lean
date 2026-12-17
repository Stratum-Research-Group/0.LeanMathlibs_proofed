import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TensorNorm
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open TensorProduct

variable {κ M A : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]
  [CommRing A] [Algebra κ A] {ι : Type u} (b : Module.Basis ι κ A)
  (htriv : ∀ c : κ, c ≠ 0 → ‖algebraMap κ M c‖₊ = 1)
  (hres : ∀ y : M, ‖y‖₊ ≤ 1 → ∃ c : κ, ‖y - algebraMap κ M c‖₊ < 1)

include htriv in
theorem tensorNorm_eq_iSup {a : A} (ha : a ≠ 0) {w : M ⊗[κ] A} (hw : denominatorNorm b w < 1) :
    denominatorNorm b ((1 : M) ⊗ₜ[κ] a + w) = 1 := by
  refine le_antisymm ((tensorNorm_add b _ _).trans (max_le (tensorNorm_one_tmul_le b htriv a) hw.le)) ?_
  have hrepr : b.repr a ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  have h := le_coeffBound ((totalBound b).repr ((1 : M) ⊗ₜ[κ] a + w)) i
  rw [map_add, Finsupp.add_apply, repr_one_tmul] at h
  have hwi : ‖(totalBound b).repr w i‖₊ < 1 := (le_coeffBound _ i).trans_lt hw
  have hne : ‖algebraMap κ M (b.repr a i)‖₊ ≠ ‖(totalBound b).repr w i‖₊ := by
    rw [htriv _ hi]; exact hwi.ne'
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hne, htriv _ hi] at h
  unfold denominatorNorm; rw [map_add]; exact (le_max_left _ _).trans h

include htriv hres in
theorem tensorNorm_decreasing {β : Type*} [Fintype β] (f : β → A) (hf : LinearIndependent κ f) (m : β → M)
    (j0 : β) (hmax : ∀ j, ‖m j‖₊ ≤ ‖m j0‖₊) (h0 : m j0 ≠ 0) :
    ∃ (a : A) (w : M ⊗[κ] A), a ≠ 0 ∧ denominatorNorm b w < 1 ∧
      ∑ j, m j ⊗ₜ[κ] f j = m j0 • ((1 : M) ⊗ₜ[κ] a + w) := by
  classical
  set l := m j0
  have hq : ∀ j, ‖m j / l‖₊ ≤ 1 := fun j => by
    rw [nnnorm_div]; exact div_le_one_of_le₀ (hmax j) zero_le
  choose c hc using fun j => hres (m j / l) (hq j)
  have hc0 : c j0 ≠ 0 := by
    intro h; have h' := hc j0
    rw [h, map_zero, sub_zero, div_self h0, nnnorm_one] at h'
    exact lt_irrefl _ h'
  refine ⟨∑ j, c j • f j, ∑ j, (m j / l - algebraMap κ M (c j)) ⊗ₜ[κ] f j, ?_, ?_, ?_⟩
  · intro ha
    exact hc0 (Fintype.linearIndependent_iff.mp hf c ha j0)
  · exact tensorNorm_sum_lt b _ _ 1 one_pos fun j _ => (tensorNorm_tmul b htriv _ _).trans_lt (hc j)
  · rw [TensorProduct.tmul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.add_tmul, add_sub_cancel, TensorProduct.smul_tmul', smul_eq_mul,
      mul_div_cancel₀ _ h0]

include htriv hres in
theorem tensorNorm_of_linearIndependent {β : Type*} [Fintype β] (f : β → A) (hf : LinearIndependent κ f) (m : β → M)
    (j : β) : ‖m j‖₊ ≤ denominatorNorm b (∑ j, m j ⊗ₜ[κ] f j) := by
  classical
  obtain ⟨j0, -, hj0⟩ :=
    Finset.exists_max_image Finset.univ (fun j => ‖m j‖₊) ⟨j, Finset.mem_univ _⟩
  by_cases h0 : m j0 = 0
  · have hle := hj0 j (Finset.mem_univ _)
    rw [h0, nnnorm_zero] at hle
    exact hle.trans zero_le
  obtain ⟨a, w, ha, hw, heq⟩ :=
    tensorNorm_decreasing b htriv hres f hf m j0 (fun j => hj0 j (Finset.mem_univ _)) h0
  rw [heq, tensorNorm_smul, tensorNorm_eq_iSup b htriv ha hw, mul_one]
  exact hj0 j (Finset.mem_univ _)

include htriv hres in
theorem tensorNorm_eq_of_decomposition (z : M ⊗[κ] A) (hz : z ≠ 0) :
    ∃ (l : M) (a : A) (w : M ⊗[κ] A), ‖l‖₊ = denominatorNorm b z ∧ a ≠ 0 ∧ denominatorNorm b w < 1 ∧
      z = l • ((1 : M) ⊗ₜ[κ] a + w) := by
  classical
  set c := (totalBound b).repr z
  have hc : c ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨i, hi⟩ := exists_coeffBound c hc
  have hci : c i ≠ 0 := by
    intro h; rw [h, nnnorm_zero] at hi
    exact hc (coeffBound_eq_zero.mp hi)
  have hmem : i ∈ c.support := Finsupp.mem_support_iff.mpr hci
  have hzs : z = ∑ j : c.support, c j ⊗ₜ[κ] b j := by
    conv_lhs => rw [← (totalBound b).linearCombination_repr z]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [totalBound, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', c]
  obtain ⟨a, w, ha, hw, heq⟩ := tensorNorm_decreasing b htriv hres (fun j : c.support => b j)
    (b.linearIndependent.comp _ Subtype.val_injective) (fun j => c j) ⟨i, hmem⟩
    (fun j => (le_coeffBound c j).trans hi.le) hci
  exact ⟨c i, a, w, hi.symm, ha, hw, hzs.trans heq⟩

include htriv hres in
theorem tensorNorm_mul [IsDomain A] (x y : M ⊗[κ] A) : denominatorNorm b (x * y) = denominatorNorm b x * denominatorNorm b y := by
  by_cases hx : x = 0; · simp [hx, tensorNorm_zero]
  by_cases hy : y = 0; · simp [hy, tensorNorm_zero]
  obtain ⟨l, a, w, hl, ha, hw, rfl⟩ := tensorNorm_eq_of_decomposition b htriv hres x hx
  obtain ⟨l', a', w', hl', ha', hw', rfl⟩ := tensorNorm_eq_of_decomposition b htriv hres y hy
  rw [smul_mul_smul_comm, tensorNorm_smul, tensorNorm_smul, tensorNorm_smul, tensorNorm_eq_iSup b htriv ha hw,
    tensorNorm_eq_iSup b htriv ha' hw', nnnorm_mul]
  have hexp : ((1 : M) ⊗ₜ[κ] a + w) * ((1 : M) ⊗ₜ[κ] a' + w') =
      (1 : M) ⊗ₜ[κ] (a * a') + ((1 : M) ⊗ₜ[κ] a * w' + (w * (1 : M) ⊗ₜ[κ] a' + w * w')) := by
    have h1 : (1 : M) ⊗ₜ[κ] (a * a') = (1 : M) ⊗ₜ[κ] a * (1 : M) ⊗ₜ[κ] a' := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h1]; ring
  have hr : denominatorNorm b ((1 : M) ⊗ₜ[κ] a * w' + (w * (1 : M) ⊗ₜ[κ] a' + w * w')) < 1 := by
    have h1 : denominatorNorm b ((1 : M) ⊗ₜ[κ] a * w') < 1 :=
      (tensorNorm_mul_le b htriv _ _).trans_lt (by
        calc denominatorNorm b ((1 : M) ⊗ₜ[κ] a) * denominatorNorm b w' ≤ 1 * denominatorNorm b w' :=
              mul_le_mul_of_nonneg_right (tensorNorm_one_tmul_le b htriv a) zero_le
          _ < 1 := by rw [one_mul]; exact hw')
    have h2 : denominatorNorm b (w * (1 : M) ⊗ₜ[κ] a') < 1 :=
      (tensorNorm_mul_le b htriv _ _).trans_lt (by
        calc denominatorNorm b w * denominatorNorm b ((1 : M) ⊗ₜ[κ] a') ≤ denominatorNorm b w * 1 :=
              mul_le_mul_of_nonneg_left (tensorNorm_one_tmul_le b htriv a') zero_le
          _ < 1 := by rw [mul_one]; exact hw)
    have h3 : denominatorNorm b (w * w') < 1 :=
      (tensorNorm_mul_le b htriv _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le hw hw'.le)
    exact (tensorNorm_add b _ _).trans_lt (max_lt h1 ((tensorNorm_add b _ _).trans_lt (max_lt h2 h3)))
  rw [hexp, tensorNorm_eq_iSup b htriv (mul_ne_zero ha ha') hr]
  simp

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
