import Desingularization.SemistableReduction.AdditivePolynomials.UnipotentTowers

open Finset MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent

def unitBall (E : Type u) [NormedField E] [IsUltrametricDist E] : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma mem_unitBall_iff {E : Type u} [NormedField E] [IsUltrametricDist E] (x : E) :
    x ∈ unitBall E ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma aeval_mem_of_forall_mem {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {σ : Type*} (O : Subring R)
    (hO : ∀ c, algebraMap κ R c ∈ O) (x : σ → R) (hx : ∀ i, x i ∈ O) (f : MvPolynomial σ κ) :
    aeval x f ∈ O := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add f g hf hg => simpa using O.add_mem hf hg
  | mul_X f i hf => simpa using O.mul_mem hf (hx i)

lemma mul_mem_of_forall_mem {R : Type u} [CommRing R] {m : ℕ} (O : Subring R) (A B : Matrix (Fin m) (Fin m) R)
    (hA : ∀ a l, A a l ∈ O) (hB : ∀ a l, B a l ∈ O) : ∀ a l, (A * B) a l ∈ O := by
  intro a l
  rw [Matrix.mul_apply]
  exact O.sum_mem fun k _ => O.mul_mem (hA a k) (hB k l)

lemma adjugate_mem_of_forall_mem {R : Type u} [CommRing R] {m : ℕ} (O : Subring R) (A : Matrix (Fin m) (Fin m) R)
    (hA : ∀ a l, A a l ∈ O) : ∀ a l, A.adjugate a l ∈ O := by
  let AO : Matrix (Fin m) (Fin m) O := fun a l => ⟨A a l, hA a l⟩
  have h : A = O.subtype.mapMatrix AO := by ext a l; rfl
  intro a l
  rw [h, ← RingHom.map_adjugate]
  exact (AO.adjugate a l).2

lemma det_eq_one_of_isUnitriangular {R : Type u} [CommRing R] {m : ℕ} (g : Matrix (Fin m) (Fin m) R) (h : IsUnitriangular g) :
    g.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular g (fun i j hij => h.2 i j hij)]
  simp [h.1]

lemma linearSubst_mul {R : Type u} [CommRing R] {m : ℕ} (h g : Matrix (Fin m) (Fin m) R) :
    linearSubst (h * g) = (linearSubst g).comp (linearSubst h) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [linearSubst, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp [MvPolynomial.algebraMap_eq]

section
variable {κ : Type u} [Field κ] {m n : ℕ}

lemma isUnitriangular_of_mem_points (T : UnipotentTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R)
    (hg : g ∈ T.points R) : IsUnitriangular g := by
  obtain ⟨x, rfl⟩ := hg
  refine ⟨fun a => ?_, fun a l hal => ?_⟩
  · simp [T.ut.1 a]
  · simp [T.ut.2 a l hal]

lemma matrix_map_aeval_zero (T : UnipotentTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    T.S.map (aeval (0 : Fin n → R)) = 1 := by
  have h := T.zero
  ext a l
  have h1 := congrFun (congrFun h a) l
  simp only [Matrix.map_apply, aeval_zero, Algebra.algebraMap_self, RingHom.id_apply] at h1 ⊢
  rw [h1]
  by_cases hal : a = l <;> simp [Matrix.one_apply, hal]

lemma one_mem_points (T : UnipotentTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] : (1 : Matrix _ _ R) ∈ T.points R :=
  ⟨0, matrix_map_aeval_zero T R⟩

lemma aeval_entries_one_eq_zero_of_isCharacter (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c)
    (R : Type u) [CommRing R] [Algebra κ R] : aeval (entries (1 : Matrix (Fin m) (Fin m) R)) c = 0 := by
  have h := hc R 1 (one_mem_points T R) 1 (one_mem_points T R)
  rw [mul_one] at h
  exact left_eq_add.mp h |>.symm ▸ rfl

lemma aeval_coordinates_matrix_map_aeval (T : UnipotentTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R) (i : Fin n) :
    aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  have h := congrArg (aeval x) (T.retr i)
  rw [aeval_X] at h
  rw [← h, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

end

end Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent
