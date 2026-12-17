import Mathlib

universe u
namespace Desingularization.PowerSeriesHomomorphisms.GaussNormExtension
open TensorProduct

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] {ι : Type u}

noncomputable def supNorm (c : ι →₀ M) : NNReal := c.support.sup fun i => ‖c i‖₊

theorem nnnorm_le_supNorm (c : ι →₀ M) (i : ι) : ‖c i‖₊ ≤ supNorm c := by
  by_cases hi : i ∈ c.support
  · exact Finset.le_sup (f := fun i => ‖c i‖₊) hi
  · rw [Finsupp.notMem_support_iff.mp hi, nnnorm_zero]; exact zero_le

theorem supNorm_le {c : ι →₀ M} {r : NNReal} (h : ∀ i, ‖c i‖₊ ≤ r) : supNorm c ≤ r :=
  Finset.sup_le fun i _ => h i

theorem supNorm_zero : supNorm (0 : ι →₀ M) = 0 := by simp [supNorm]

theorem supNorm_add_le_max (c d : ι →₀ M) : supNorm (c + d) ≤ max (supNorm c) (supNorm d) :=
  supNorm_le fun i => by
    rw [Finsupp.add_apply]
    exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le_max (nnnorm_le_supNorm _ _) (nnnorm_le_supNorm _ _))

theorem exists_supNorm_eq_nnnorm (c : ι →₀ M) (hc : c ≠ 0) : ∃ i, supNorm c = ‖c i‖₊ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup c.support (Finsupp.support_nonempty_iff.mpr hc)
    (fun i => ‖c i‖₊)
  exact ⟨i, hi⟩

theorem supNorm_smul (m : M) (c : ι →₀ M) : supNorm (m • c) = ‖m‖₊ * supNorm c := by
  refine le_antisymm (supNorm_le fun i => ?_) ?_
  · rw [Finsupp.smul_apply, smul_eq_mul, nnnorm_mul]
    exact mul_le_mul_of_nonneg_left (nnnorm_le_supNorm _ _) zero_le
  · by_cases hc : c = 0
    · simp [hc, supNorm_zero]
    obtain ⟨i, hi⟩ := exists_supNorm_eq_nnnorm c hc
    rw [hi, ← nnnorm_mul, ← smul_eq_mul, ← Finsupp.smul_apply]
    exact nnnorm_le_supNorm _ _

theorem supNorm_eq_zero {c : ι →₀ M} : supNorm c = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ supNorm_zero⟩
  ext i
  have := nnnorm_le_supNorm c i
  rw [h, nonpos_iff_eq_zero, nnnorm_eq_zero] at this
  simpa using this
end

section
variable {κ M A : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]
  [CommRing A] [Algebra κ A] {ι : Type u} (b : Module.Basis ι κ A)

noncomputable def baseChangeBasis : Module.Basis ι M (M ⊗[κ] A) := Algebra.TensorProduct.basis M b

noncomputable def gaussNorm (z : M ⊗[κ] A) : NNReal := supNorm ((baseChangeBasis b).repr z)

theorem gaussNorm_add_le_max (x y : M ⊗[κ] A) : gaussNorm b (x + y) ≤ max (gaussNorm b x) (gaussNorm b y) := by
  unfold gaussNorm; rw [map_add]; exact supNorm_add_le_max _ _

theorem gaussNorm_smul (m : M) (x : M ⊗[κ] A) : gaussNorm b (m • x) = ‖m‖₊ * gaussNorm b x := by
  unfold gaussNorm; rw [map_smul]; exact supNorm_smul _ _

theorem gaussNorm_zero : gaussNorm b (0 : M ⊗[κ] A) = 0 := by unfold gaussNorm; rw [map_zero]; exact supNorm_zero

theorem gaussNorm_eq_zero {x : M ⊗[κ] A} : gaussNorm b x = 0 ↔ x = 0 := by
  unfold gaussNorm; rw [supNorm_eq_zero, LinearEquiv.map_eq_zero_iff]

theorem gaussNorm_neg (x : M ⊗[κ] A) : gaussNorm b (-x) = gaussNorm b x := by
  rw [← neg_one_smul M x, gaussNorm_smul, nnnorm_neg, nnnorm_one, one_mul]

theorem gaussNorm_sub_le_max (x y : M ⊗[κ] A) : gaussNorm b (x - y) ≤ max (gaussNorm b x) (gaussNorm b y) := by
  rw [sub_eq_add_neg, ← gaussNorm_neg b y]; exact gaussNorm_add_le_max b _ _

theorem baseChangeBasis_repr_one_tmul (a : A) (i : ι) :
    (baseChangeBasis b).repr ((1 : M) ⊗ₜ[κ] a) i = algebraMap κ M (b.repr a i) := by
  simp [baseChangeBasis]

variable (htriv : ∀ c : κ, c ≠ 0 → ‖algebraMap κ M c‖₊ = 1)
include htriv

theorem nnnorm_algebraMap_le (c : κ) : ‖algebraMap κ M c‖₊ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [htriv c hc]

theorem gaussNorm_one_tmul_le (a : A) : gaussNorm b ((1 : M) ⊗ₜ[κ] a) ≤ 1 :=
  supNorm_le fun i => by rw [baseChangeBasis_repr_one_tmul]; exact nnnorm_algebraMap_le htriv _

theorem gaussNorm_one_tmul_of_ne_zero {a : A} (ha : a ≠ 0) : gaussNorm b ((1 : M) ⊗ₜ[κ] a) = 1 := by
  refine le_antisymm (gaussNorm_one_tmul_le b htriv a) ?_
  have : b.repr a ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp this
  have h := nnnorm_le_supNorm ((baseChangeBasis b).repr ((1 : M) ⊗ₜ[κ] a)) i
  rw [baseChangeBasis_repr_one_tmul, htriv _ hi] at h
  exact h

theorem gaussNorm_tmul_le (m : M) (a : A) : gaussNorm b (m ⊗ₜ[κ] a) ≤ ‖m‖₊ := by
  have : m ⊗ₜ[κ] a = m • ((1 : M) ⊗ₜ[κ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this, gaussNorm_smul]
  exact (mul_le_mul_of_nonneg_left (gaussNorm_one_tmul_le b htriv a) zero_le).trans (by rw [mul_one])

omit htriv in
theorem gaussNorm_sum_le {β : Type*} (s : Finset β) (z : β → M ⊗[κ] A) (r : NNReal)
    (h : ∀ k ∈ s, gaussNorm b (z k) ≤ r) : gaussNorm b (∑ k ∈ s, z k) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (gaussNorm_add_le_max b _ _).trans (max_le (h a (by simp)) (ih fun k hk => h k (by simp [hk])))

omit htriv in
theorem gaussNorm_sum_lt {β : Type*} (s : Finset β) (z : β → M ⊗[κ] A) (r : NNReal) (hr : 0 < r)
    (h : ∀ k ∈ s, gaussNorm b (z k) < r) : gaussNorm b (∑ k ∈ s, z k) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [gaussNorm_zero] using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (gaussNorm_add_le_max b _ _).trans_lt (max_lt (h a (by simp)) (ih fun k hk => h k (by simp [hk])))

theorem gaussNorm_mul_le (x y : M ⊗[κ] A) : gaussNorm b (x * y) ≤ gaussNorm b x * gaussNorm b y := by
  have hx : x = ((baseChangeBasis b).repr x).sum fun i c => c • baseChangeBasis b i := by
    conv_lhs => rw [← (baseChangeBasis b).linearCombination_repr x]
    rfl
  have hy : y = ((baseChangeBasis b).repr y).sum fun i c => c • baseChangeBasis b i := by
    conv_lhs => rw [← (baseChangeBasis b).linearCombination_repr y]
    rfl
  have hb : ∀ i j, baseChangeBasis b i * baseChangeBasis b j = (1 : M) ⊗ₜ[κ] (b i * b j) := by
    intro i j
    simp [baseChangeBasis, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul]
  conv_lhs => rw [hx, hy]
  rw [Finsupp.sum_mul]
  refine gaussNorm_sum_le b _ _ _ fun i _ => ?_
  dsimp only
  rw [Finsupp.mul_sum]
  refine gaussNorm_sum_le b _ _ _ fun j _ => ?_
  dsimp only
  rw [smul_mul_smul_comm, gaussNorm_smul, hb, nnnorm_mul]
  calc ‖(baseChangeBasis b).repr x i‖₊ * ‖(baseChangeBasis b).repr y j‖₊ * gaussNorm b ((1 : M) ⊗ₜ[κ] (b i * b j))
      ≤ ‖(baseChangeBasis b).repr x i‖₊ * ‖(baseChangeBasis b).repr y j‖₊ * 1 :=
        mul_le_mul_of_nonneg_left (gaussNorm_one_tmul_le b htriv _) zero_le
    _ ≤ gaussNorm b x * gaussNorm b y := by
        rw [mul_one]; exact mul_le_mul' (nnnorm_le_supNorm _ _) (nnnorm_le_supNorm _ _)

end
end Desingularization.PowerSeriesHomomorphisms.GaussNormExtension
