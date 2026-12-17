import Desingularization.LogResolution.OrthonormalPBasis.FrameReductionLift
import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)

lemma norm_le_one_of_norm_sub_le_one {a c : M} (ha : ‖a‖ ≤ 1) (h : ‖a - c‖ ≤ 1) : ‖c‖ ≤ 1 := by
  have hc : c = a + -(a - c) := by ring
  rw [hc]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ?_)
  rw [norm_neg]
  exact h

lemma exists_mem_residue_eq (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    ∃ a : normValuationSubring M, (a : M) ∈ K1 ∧ IsLocalRing.residue (normValuationSubring M) a = k := by
  obtain ⟨a0, rfl⟩ := IsLocalRing.residue_surjective k
  by_cases h : ‖(a0 : M)‖ < 1
  · refine ⟨0, K1.zero_mem, ?_⟩
    rw [map_zero, eq_comm, residue_eq_zero_iff_norm_lt_one]
    exact h
  · have h1 : ‖(a0 : M)‖ = 1 := le_antisymm (mem_normValuationSubring_iff.1 a0.2) (not_lt.1 h)
    have hne : (a0 : M) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    obtain ⟨c, hc, hlt⟩ := himm _ hne
    rw [h1] at hlt
    have hc1 : ‖c‖ ≤ 1 := norm_le_one_of_norm_sub_le_one h1.le hlt.le
    refine ⟨⟨c, mem_normValuationSubring_iff.2 hc1⟩, hc, ?_⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]
    show ‖c - (a0 : M)‖ < 1
    rw [norm_sub_rev]
    exact hlt

noncomputable def residueLift (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) : normValuationSubring M :=
  (exists_mem_residue_eq K1 himm k).choose

lemma residueLift_mem (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    ((residueLift K1 himm k : normValuationSubring M) : M) ∈ K1 := (exists_mem_residue_eq K1 himm k).choose_spec.1

lemma residue_residueLift (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    IsLocalRing.residue (normValuationSubring M) (residueLift K1 himm k) = k := (exists_mem_residue_eq K1 himm k).choose_spec.2

lemma norm_residueLift_le_one (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    ‖((residueLift K1 himm k : normValuationSubring M) : M)‖ ≤ 1 := mem_normValuationSubring_iff.1 (residueLift K1 himm k).2

end

section
variable {M : Type u} [NormedField M]

lemma bddBelow_range_norm_sub (a : M) (E : Subfield M) : BddBelow (Set.range fun c : E => ‖a - c‖) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩

lemma distToSubfield_le_of_mem {a c : M} {E : Subfield M} (hc : c ∈ E) {r : ℝ} (h : ‖a - c‖ ≤ r) :
    distToSubfield a E ≤ r :=
  (ciInf_le (bddBelow_range_norm_sub a E) (⟨c, hc⟩ : E)).trans h

lemma exists_mem_norm_sub_lt_of_distToSubfield_lt {a : M} {E : Subfield M} {r : ℝ} (h : distToSubfield a E < r) :
    ∃ c ∈ E, ‖a - c‖ < r := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

lemma distToSubfield_le_of_forall_lt {a : M} {E : Subfield M} {r : ℝ}
    (h : ∀ r', r < r' → ∃ c ∈ E, ‖a - c‖ ≤ r') : distToSubfield a E ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc, hle⟩ := h ((r + distToSubfield a E) / 2) (by linarith)
  have := distToSubfield_le_of_mem hc hle
  linarith

end

section
variable {F : Type u} [Field F] {m : ℕ}

lemma isLowerUnitriangular_mul {A B : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) : IsLowerUnitriangular (A * B) :=
  ⟨fun a => by rw [mul_apply_diag_of_isLowerTriangular hA.2 hB.2, hA.1, hB.1, one_mul], isLowerTriangular_mul hA.2 hB.2⟩

lemma det_eq_one_of_isLowerUnitriangular {A : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) : A.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular A (matrix_isLowerTriangular_of_isLowerTriangular hA.2)]
  simp [hA.1]

lemma isLowerUnitriangular_inv {A : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) : IsLowerUnitriangular A⁻¹ := by
  have hi : IsLowerTriangular A⁻¹ := isLowerTriangular_inv hA.2 (fun a => by simp [hA.1])
  refine ⟨fun a => ?_, hi⟩
  have hu : IsUnit A.det := by rw [det_eq_one_of_isLowerUnitriangular hA]; exact isUnit_one
  have := congrFun (congrFun (Matrix.mul_nonsing_inv A hu) a) a
  rwa [mul_apply_diag_of_isLowerTriangular hA.2 hi, Matrix.one_apply_eq, hA.1, one_mul] at this

lemma inv_eq_adjugate_of_isLowerUnitriangular {A : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, det_eq_one_of_isLowerUnitriangular hA]; simp

lemma isLowerUnitriangular_one : IsLowerUnitriangular (1 : Matrix (Fin m) (Fin m) F) :=
  ⟨fun a => by simp, fun a l h => by simp [Matrix.one_apply_ne h.ne]⟩

def EntriesMemSubring (S : Subring F) (A : Matrix (Fin m) (Fin m) F) : Prop := ∀ a l, A a l ∈ S

lemma entriesMemSubring_mul {S : Subring F} {A B : Matrix (Fin m) (Fin m) F} (hA : EntriesMemSubring S A) (hB : EntriesMemSubring S B) :
    EntriesMemSubring S (A * B) := fun a l => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => S.mul_mem (hA a k) (hB k l)

lemma entriesMemSubring_one (S : Subring F) : EntriesMemSubring S (1 : Matrix (Fin m) (Fin m) F) := fun a l => by
  by_cases h : a = l
  · subst h; simp [S.one_mem]
  · simp [Matrix.one_apply_ne h, S.zero_mem]

lemma entriesMemSubring_adjugate {S : Subring F} {A : Matrix (Fin m) (Fin m) F} (hA : EntriesMemSubring S A) :
    EntriesMemSubring S A.adjugate := by
  let subfieldMatrix : Matrix (Fin m) (Fin m) S := fun a l => ⟨A a l, hA a l⟩
  have hA0 : A = S.subtype.mapMatrix subfieldMatrix := by ext a l; rfl
  intro a l
  rw [hA0, ← RingHom.map_adjugate]
  exact (subfieldMatrix.adjugate a l).2

lemma entriesMemSubring_inv {S : Subring F} {A : Matrix (Fin m) (Fin m) F} (hu : IsLowerUnitriangular A) (hA : EntriesMemSubring S A) :
    EntriesMemSubring S A⁻¹ := by
  rw [inv_eq_adjugate_of_isLowerUnitriangular hu]
  exact entriesMemSubring_adjugate hA

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] {m : ℕ}

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → M) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_mul_apply_le_mul {A B : Matrix (Fin m) (Fin m) M} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∀ a l, ‖A a l‖ ≤ x) (hB : ∀ a l, ‖B a l‖ ≤ y) (a l : Fin m) : ‖(A * B) a l‖ ≤ x * y := by
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg hx hy) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA a k) (hB k l) (norm_nonneg _) hx

lemma norm_det_le_one {A : Matrix (Fin m) (Fin m) M} (hA : ∀ a l, ‖A a l‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun σ _ => ?_
  have hp : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using hp
  · rw [Units.neg_smul, one_smul, norm_neg]
    exact hp

lemma norm_adjugate_apply_le_one {A : Matrix (Fin m) (Fin m) M} (hA : ∀ a l, ‖A a l‖ ≤ 1) (a l : Fin m) :
    ‖A.adjugate a l‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one fun i j => ?_
  by_cases h : i = l
  · subst h
    rw [Matrix.updateRow_self]
    by_cases h' : j = a
    · subst h'; simp
    · simp [h']
  · rw [Matrix.updateRow_ne h]
    exact hA i j

lemma norm_inv_apply_le_one {A : Matrix (Fin m) (Fin m) M} (hu : IsLowerUnitriangular A) (hA : ∀ a l, ‖A a l‖ ≤ 1)
    (a l : Fin m) : ‖A⁻¹ a l‖ ≤ 1 := by
  rw [inv_eq_adjugate_of_isLowerUnitriangular hu]
  exact norm_adjugate_apply_le_one hA a l

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
