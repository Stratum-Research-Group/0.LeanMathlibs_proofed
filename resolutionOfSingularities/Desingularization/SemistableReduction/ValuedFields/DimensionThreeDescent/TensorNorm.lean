import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open TensorProduct

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] {ι : Type u}

noncomputable def normalizingConstant (c : ι →₀ M) : NNReal := c.support.sup fun i => ‖c i‖₊

theorem le_coeffBound (c : ι →₀ M) (i : ι) : ‖c i‖₊ ≤ normalizingConstant c := by
  by_cases hi : i ∈ c.support
  · exact Finset.le_sup (f := fun i => ‖c i‖₊) hi
  · rw [Finsupp.notMem_support_iff.mp hi, nnnorm_zero]; exact zero_le

theorem coeffBound_le {c : ι →₀ M} {r : NNReal} (h : ∀ i, ‖c i‖₊ ≤ r) : normalizingConstant c ≤ r :=
  Finset.sup_le fun i _ => h i

theorem coeffBound_zero : normalizingConstant (0 : ι →₀ M) = 0 := by simp [normalizingConstant]

theorem coeffBound_add (c d : ι →₀ M) : normalizingConstant (c + d) ≤ max (normalizingConstant c) (normalizingConstant d) :=
  coeffBound_le fun i => by
    rw [Finsupp.add_apply]
    exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le_max (le_coeffBound _ _) (le_coeffBound _ _))

theorem exists_coeffBound (c : ι →₀ M) (hc : c ≠ 0) : ∃ i, normalizingConstant c = ‖c i‖₊ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup c.support (Finsupp.support_nonempty_iff.mpr hc)
    (fun i => ‖c i‖₊)
  exact ⟨i, hi⟩

theorem coeffBound_smul (m : M) (c : ι →₀ M) : normalizingConstant (m • c) = ‖m‖₊ * normalizingConstant c := by
  refine le_antisymm (coeffBound_le fun i => ?_) ?_
  · rw [Finsupp.smul_apply, smul_eq_mul, nnnorm_mul]
    exact mul_le_mul_of_nonneg_left (le_coeffBound _ _) zero_le
  · by_cases hc : c = 0
    · simp [hc, coeffBound_zero]
    obtain ⟨i, hi⟩ := exists_coeffBound c hc
    rw [hi, ← nnnorm_mul, ← smul_eq_mul, ← Finsupp.smul_apply]
    exact le_coeffBound _ _

theorem coeffBound_eq_zero {c : ι →₀ M} : normalizingConstant c = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ coeffBound_zero⟩
  ext i
  have := le_coeffBound c i
  rw [h, nonpos_iff_eq_zero, nnnorm_eq_zero] at this
  simpa using this
end

section
variable {κ M A : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]
  [CommRing A] [Algebra κ A] {ι : Type u} (b : Module.Basis ι κ A)

noncomputable def totalBound : Module.Basis ι M (M ⊗[κ] A) := Algebra.TensorProduct.basis M b

noncomputable def denominatorNorm (z : M ⊗[κ] A) : NNReal := normalizingConstant ((totalBound b).repr z)

theorem tensorNorm_add (x y : M ⊗[κ] A) : denominatorNorm b (x + y) ≤ max (denominatorNorm b x) (denominatorNorm b y) := by
  unfold denominatorNorm; rw [map_add]; exact coeffBound_add _ _

theorem tensorNorm_smul (m : M) (x : M ⊗[κ] A) : denominatorNorm b (m • x) = ‖m‖₊ * denominatorNorm b x := by
  unfold denominatorNorm; rw [map_smul]; exact coeffBound_smul _ _

theorem tensorNorm_zero : denominatorNorm b (0 : M ⊗[κ] A) = 0 := by unfold denominatorNorm; rw [map_zero]; exact coeffBound_zero

theorem tensorNorm_eq_zero {x : M ⊗[κ] A} : denominatorNorm b x = 0 ↔ x = 0 := by
  unfold denominatorNorm; rw [coeffBound_eq_zero, LinearEquiv.map_eq_zero_iff]

theorem tensorNorm_neg (x : M ⊗[κ] A) : denominatorNorm b (-x) = denominatorNorm b x := by
  rw [← neg_one_smul M x, tensorNorm_smul, nnnorm_neg, nnnorm_one, one_mul]

theorem tensorNorm_sub (x y : M ⊗[κ] A) : denominatorNorm b (x - y) ≤ max (denominatorNorm b x) (denominatorNorm b y) := by
  rw [sub_eq_add_neg, ← tensorNorm_neg b y]; exact tensorNorm_add b _ _

theorem repr_one_tmul (a : A) (i : ι) :
    (totalBound b).repr ((1 : M) ⊗ₜ[κ] a) i = algebraMap κ M (b.repr a i) := by
  simp [totalBound]

variable (htriv : ∀ c : κ, c ≠ 0 → ‖algebraMap κ M c‖₊ = 1)
include htriv

theorem nnnorm_algebraMap_le (c : κ) : ‖algebraMap κ M c‖₊ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [htriv c hc]

theorem tensorNorm_one_tmul_le (a : A) : denominatorNorm b ((1 : M) ⊗ₜ[κ] a) ≤ 1 :=
  coeffBound_le fun i => by rw [repr_one_tmul]; exact nnnorm_algebraMap_le htriv _

theorem tensorNorm_one_tmul {a : A} (ha : a ≠ 0) : denominatorNorm b ((1 : M) ⊗ₜ[κ] a) = 1 := by
  refine le_antisymm (tensorNorm_one_tmul_le b htriv a) ?_
  have : b.repr a ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp this
  have h := le_coeffBound ((totalBound b).repr ((1 : M) ⊗ₜ[κ] a)) i
  rw [repr_one_tmul, htriv _ hi] at h
  exact h

theorem tensorNorm_tmul (m : M) (a : A) : denominatorNorm b (m ⊗ₜ[κ] a) ≤ ‖m‖₊ := by
  have : m ⊗ₜ[κ] a = m • ((1 : M) ⊗ₜ[κ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this, tensorNorm_smul]
  exact (mul_le_mul_of_nonneg_left (tensorNorm_one_tmul_le b htriv a) zero_le).trans (by rw [mul_one])

omit htriv in
theorem tensorNorm_sum_le {β : Type*} (s : Finset β) (z : β → M ⊗[κ] A) (r : NNReal)
    (h : ∀ k ∈ s, denominatorNorm b (z k) ≤ r) : denominatorNorm b (∑ k ∈ s, z k) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (tensorNorm_add b _ _).trans (max_le (h a (by simp)) (ih fun k hk => h k (by simp [hk])))

omit htriv in
theorem tensorNorm_sum_lt {β : Type*} (s : Finset β) (z : β → M ⊗[κ] A) (r : NNReal) (hr : 0 < r)
    (h : ∀ k ∈ s, denominatorNorm b (z k) < r) : denominatorNorm b (∑ k ∈ s, z k) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [tensorNorm_zero] using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (tensorNorm_add b _ _).trans_lt (max_lt (h a (by simp)) (ih fun k hk => h k (by simp [hk])))

theorem tensorNorm_mul_le (x y : M ⊗[κ] A) : denominatorNorm b (x * y) ≤ denominatorNorm b x * denominatorNorm b y := by
  have hx : x = ((totalBound b).repr x).sum fun i c => c • totalBound b i := by
    conv_lhs => rw [← (totalBound b).linearCombination_repr x]
    rfl
  have hy : y = ((totalBound b).repr y).sum fun i c => c • totalBound b i := by
    conv_lhs => rw [← (totalBound b).linearCombination_repr y]
    rfl
  have hb : ∀ i j, totalBound b i * totalBound b j = (1 : M) ⊗ₜ[κ] (b i * b j) := by
    intro i j
    simp [totalBound, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul]
  conv_lhs => rw [hx, hy]
  rw [Finsupp.sum_mul]
  refine tensorNorm_sum_le b _ _ _ fun i _ => ?_
  dsimp only
  rw [Finsupp.mul_sum]
  refine tensorNorm_sum_le b _ _ _ fun j _ => ?_
  dsimp only
  rw [smul_mul_smul_comm, tensorNorm_smul, hb, nnnorm_mul]
  calc ‖(totalBound b).repr x i‖₊ * ‖(totalBound b).repr y j‖₊ * denominatorNorm b ((1 : M) ⊗ₜ[κ] (b i * b j))
      ≤ ‖(totalBound b).repr x i‖₊ * ‖(totalBound b).repr y j‖₊ * 1 :=
        mul_le_mul_of_nonneg_left (tensorNorm_one_tmul_le b htriv _) zero_le
    _ ≤ denominatorNorm b x * denominatorNorm b y := by
        rw [mul_one]; exact mul_le_mul' (le_coeffBound _ _) (le_coeffBound _ _)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
