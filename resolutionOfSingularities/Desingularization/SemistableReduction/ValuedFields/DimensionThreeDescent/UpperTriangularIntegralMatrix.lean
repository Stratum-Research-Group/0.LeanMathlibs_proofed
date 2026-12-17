import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ReductionTransfer
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)

lemma norm_le_one_of_norm_sub_lt {a c : M} (ha : ‖a‖ ≤ 1) (h : ‖a - c‖ ≤ 1) : ‖c‖ ≤ 1 := by
  have : c = a + -(a - c) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rw [norm_neg]; exact h))

lemma exists_lift (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : residue M) :
    ∃ a : extensionIntegers M, (a : M) ∈ K1 ∧ IsLocalRing.residue (extensionIntegers M) a = k := by
  obtain ⟨a0, rfl⟩ := IsLocalRing.residue_surjective k
  by_cases h : ‖(a0 : M)‖ < 1
  · refine ⟨0, K1.zero_mem, ?_⟩
    rw [map_zero, eq_comm, residue_eq_zero_iff_norm_lt_one]
    exact h
  · have h1 : ‖(a0 : M)‖ = 1 := le_antisymm (mem_integers.1 a0.2) (not_lt.1 h)
    have hne : (a0 : M) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    obtain ⟨c, hc, hlt⟩ := himm _ hne
    rw [h1] at hlt
    have hc1 : ‖c‖ ≤ 1 := norm_le_one_of_norm_sub_lt h1.le hlt.le
    refine ⟨⟨c, mem_integers.2 hc1⟩, hc, ?_⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]
    show ‖c - (a0 : M)‖ < 1
    rw [norm_sub_rev]
    exact hlt

noncomputable def liftMap (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : residue M) : extensionIntegers M :=
  (exists_lift K1 himm k).choose

lemma lift_mem (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : residue M) :
    ((liftMap K1 himm k : extensionIntegers M) : M) ∈ K1 := (exists_lift K1 himm k).choose_spec.1

lemma residue_lift (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : residue M) :
    IsLocalRing.residue (extensionIntegers M) (liftMap K1 himm k) = k := (exists_lift K1 himm k).choose_spec.2

lemma norm_lift (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : residue M) :
    ‖((liftMap K1 himm k : extensionIntegers M) : M)‖ ≤ 1 := mem_integers.1 (liftMap K1 himm k).2

end

section
variable {M : Type u} [NormedField M]

lemma defect_bddAbove (a : M) (E : Subfield M) : BddBelow (Set.range fun c : E => ‖a - c‖) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩

lemma defect_le_of_mem {a c : M} {E : Subfield M} (hc : c ∈ E) {r : ℝ} (h : ‖a - c‖ ≤ r) :
    differential a E ≤ r :=
  (ciInf_le (defect_bddAbove a E) (⟨c, hc⟩ : E)).trans h

lemma exists_of_defect_lt {a : M} {E : Subfield M} {r : ℝ} (h : differential a E < r) :
    ∃ c ∈ E, ‖a - c‖ < r := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

lemma defect_le_of_forall {a : M} {E : Subfield M} {r : ℝ}
    (h : ∀ r', r < r' → ∃ c ∈ E, ‖a - c‖ ≤ r') : differential a E ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc, hle⟩ := h ((r + differential a E) / 2) (by linarith)
  have := defect_le_of_mem hc hle
  linarith

end

section
variable {F : Type u} [Field F] {m : ℕ}

lemma upperTriangular_mul {A B : Matrix (Fin m) (Fin m) F} (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) : IsUpperTriangular (A * B) :=
  ⟨fun a => by rw [lowerTriangular_mul_diagonal hA.2 hB.2, hA.1, hB.1, one_mul], lowerTriangular_mul hA.2 hB.2⟩

lemma upperTriangular_det {A : Matrix (Fin m) (Fin m) F} (hA : IsUpperTriangular A) : A.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular A (isLowerTriangular_mk hA.2)]
  simp [hA.1]

lemma upperTriangular_inv {A : Matrix (Fin m) (Fin m) F} (hA : IsUpperTriangular A) : IsUpperTriangular A⁻¹ := by
  have hi : IsLowerTriangular A⁻¹ := lowerTriangular_inv hA.2 (fun a => by simp [hA.1])
  refine ⟨fun a => ?_, hi⟩
  have hu : IsUnit A.det := by rw [upperTriangular_det hA]; exact isUnit_one
  have := congrFun (congrFun (Matrix.mul_nonsing_inv A hu) a) a
  rwa [lowerTriangular_mul_diagonal hA.2 hi, Matrix.one_apply_eq, hA.1, one_mul] at this

lemma upperTriangular_inv_eq_adjugate {A : Matrix (Fin m) (Fin m) F} (hA : IsUpperTriangular A) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, upperTriangular_det hA]; simp

lemma upperTriangular_one : IsUpperTriangular (1 : Matrix (Fin m) (Fin m) F) :=
  ⟨fun a => by simp, fun a l h => by simp [Matrix.one_apply_ne h.ne]⟩

def MemScalarSet (S : Subring F) (A : Matrix (Fin m) (Fin m) F) : Prop := ∀ a l, A a l ∈ S

lemma mul_mem {S : Subring F} {A B : Matrix (Fin m) (Fin m) F} (hA : MemScalarSet S A) (hB : MemScalarSet S B) :
    MemScalarSet S (A * B) := fun a l => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => S.mul_mem (hA a k) (hB k l)

lemma one_mem (S : Subring F) : MemScalarSet S (1 : Matrix (Fin m) (Fin m) F) := fun a l => by
  by_cases h : a = l
  · subst h; simp [S.one_mem]
  · simp [Matrix.one_apply_ne h, S.zero_mem]

lemma adjugate_mem {S : Subring F} {A : Matrix (Fin m) (Fin m) F} (hA : MemScalarSet S A) :
    MemScalarSet S A.adjugate := by
  let integralMatrix : Matrix (Fin m) (Fin m) S := fun a l => ⟨A a l, hA a l⟩
  have hA0 : A = S.subtype.mapMatrix integralMatrix := by ext a l; rfl
  intro a l
  rw [hA0, ← RingHom.map_adjugate]
  exact (integralMatrix.adjugate a l).2

lemma inv_mem {S : Subring F} {A : Matrix (Fin m) (Fin m) F} (hu : IsUpperTriangular A) (hA : MemScalarSet S A) :
    MemScalarSet S A⁻¹ := by
  rw [upperTriangular_inv_eq_adjugate hu]; exact adjugate_mem hA

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] {m : ℕ}

lemma norm_sum_le_sup {ι : Type*} (s : Finset ι) (f : ι → M) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_mul_apply_le {A B : Matrix (Fin m) (Fin m) M} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∀ a l, ‖A a l‖ ≤ x) (hB : ∀ a l, ‖B a l‖ ≤ y) (a l : Fin m) : ‖(A * B) a l‖ ≤ x * y := by
  rw [Matrix.mul_apply]
  refine norm_sum_le_sup _ _ (mul_nonneg hx hy) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA a k) (hB k l) (norm_nonneg _) hx

lemma norm_det_le_one {A : Matrix (Fin m) (Fin m) M} (hA : ∀ a l, ‖A a l‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_sum_le_sup _ _ zero_le_one fun σ _ => ?_
  have hp : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using hp
  · rw [Units.neg_smul, one_smul, norm_neg]; exact hp

lemma norm_adjugate_le_one {A : Matrix (Fin m) (Fin m) M} (hA : ∀ a l, ‖A a l‖ ≤ 1) (a l : Fin m) :
    ‖A.adjugate a l‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one fun i j => ?_
  by_cases h : i = l
  · subst h
    rw [Matrix.updateRow_self]
    by_cases h' : j = a
    · subst h'; simp
    · simp [h']
  · rw [Matrix.updateRow_ne h]; exact hA i j

lemma norm_inv_le_one {A : Matrix (Fin m) (Fin m) M} (hu : IsUpperTriangular A) (hA : ∀ a l, ‖A a l‖ ≤ 1)
    (a l : Fin m) : ‖A⁻¹ a l‖ ≤ 1 := by
  rw [upperTriangular_inv_eq_adjugate hu]; exact norm_adjugate_le_one hA a l

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
