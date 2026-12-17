import Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialCoefficients

open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem map_aeval_map_algHom {σ : Type} {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R]
    [Algebra κ R] (M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)) (y : σ → B) (φ : B →ₐ[κ] R) :
    (M.map (aeval y)).map φ = M.map (aeval fun i => φ (y i)) := by
  ext a b
  simp only [Matrix.map_apply]
  rw [← AlgHom.comp_apply, comp_aeval]

noncomputable def genericMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a b => X (a, b)

theorem genericMatrix_map_aeval_entries {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericMatrix (κ := κ)).map (aeval (entries g)) = g := by
  ext a b; simp [genericMatrix, entries]

variable {n : ℕ} (T : UnipotentTower κ m (1 + n))

def firstIndex (n : ℕ) : Fin (1 + n) := Fin.castAdd n 0

noncomputable def sectionMatrix {R : Type u} [CommRing R] [Algebra κ R] (t : R) : Matrix (Fin m) (Fin m) R :=
  T.S.map (aeval (Pi.single (firstIndex n) t))

theorem sectionMatrix_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (t : B) : (sectionMatrix T t).map φ = sectionMatrix T (φ t) := by
  rw [sectionMatrix, sectionMatrix, map_aeval_map_algHom]
  have hf : (fun i : Fin (1 + n) => φ ((Pi.single (firstIndex n) t : Fin (1 + n) → B) i)) =
      Pi.single (firstIndex n) (φ t) := by
    funext i
    by_cases h : i = firstIndex n
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [hf]

theorem sectionMatrix_mem_points {R : Type u} [CommRing R] [Algebra κ R] (t : R) : sectionMatrix T t ∈ T.points R := matrix_map_aeval_mem_points T _

theorem firstCoordinate_sectionMatrix {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entries (sectionMatrix T t)) (T.ξ (firstIndex n)) = t := by
  rw [sectionMatrix, aeval_coordinates_matrix_map_aeval]; simp

theorem sectionMatrix_zero (R : Type u) [CommRing R] [Algebra κ R] : sectionMatrix T (0 : R) = 1 := by
  rw [sectionMatrix, Pi.single_zero]; exact matrix_map_aeval_zero T R

theorem firstCoordinate_mul_eq_add {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) :
    aeval (entries (g * g')) (T.ξ (firstIndex n)) = aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n)) :=
  (aeval_coordinates_mul_of_forall_lt_eq_zero T hg hg' (firstIndex n) (fun l hl => absurd hl (by simp [firstIndex, Fin.lt_def]))).2

theorem isCharacter_firstCoordinate : T.IsCharacter (T.ξ (firstIndex n)) := fun _ _ _ _ hg _ hg' => firstCoordinate_mul_eq_add T hg hg'

theorem adjugate_sectionMatrix_mem_points {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    (sectionMatrix T t).adjugate ∈ T.points R ∧ (sectionMatrix T t).adjugate * sectionMatrix T t = 1 ∧
      sectionMatrix T t * (sectionMatrix T t).adjugate = 1 := by
  have hd : (sectionMatrix T t).det = 1 := det_eq_one_of_isUnitriangular (isUnitriangular_of_mem_points T (sectionMatrix_mem_points T t))
  have h1 : (sectionMatrix T t).adjugate * sectionMatrix T t = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
  have h2 : sectionMatrix T t * (sectionMatrix T t).adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  obtain ⟨h, hh, hs, -⟩ := exists_mul_eq_one_of_mem_points T (sectionMatrix_mem_points T t)
  have : (sectionMatrix T t).adjugate = h := by
    calc (sectionMatrix T t).adjugate = (sectionMatrix T t).adjugate * (sectionMatrix T t * h) := by rw [hs, mul_one]
      _ = h := by rw [← mul_assoc, h1, one_mul]
  exact ⟨this ▸ hh, h1, h2⟩

noncomputable def sectionAdjugateMul {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))).adjugate * g

theorem sectionAdjugateMul_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : sectionAdjugateMul T g ∈ T.points R ∧ aeval (entries (sectionAdjugateMul T g)) (T.ξ (firstIndex n)) = 0 := by
  set t := aeval (entries g) (T.ξ (firstIndex n))
  obtain ⟨ha, h1, -⟩ := adjugate_sectionMatrix_mem_points T t
  refine ⟨mul_mem_points T ha hg, ?_⟩
  have e1 := firstCoordinate_mul_eq_add T ha (sectionMatrix_mem_points T t)
  rw [h1, aeval_entries_one_eq_zero_of_isCharacter T (isCharacter_firstCoordinate T), firstCoordinate_sectionMatrix] at e1
  rw [sectionAdjugateMul, firstCoordinate_mul_eq_add T ha hg]
  rw [← neg_eq_of_add_eq_zero_left e1.symm]
  simp [t]

theorem eq_sectionMatrix_mul_sectionAdjugateMul {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    g = sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n))) * sectionAdjugateMul T g := by
  rw [sectionAdjugateMul, ← mul_assoc, (adjugate_sectionMatrix_mem_points T _).2.2, one_mul]

theorem sectionAdjugateMul_eq_self_of_aeval_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (h : aeval (entries g) (T.ξ (firstIndex n)) = 0) : sectionAdjugateMul T g = g := by
  rw [sectionAdjugateMul, h, sectionMatrix_zero, Matrix.adjugate_one, one_mul]

theorem sectionMatrix_mul_of_firstCoordinate_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (t : R) {k : Matrix (Fin m) (Fin m) R}
    (hk : k ∈ T.points R) (hk0 : aeval (entries k) (T.ξ (firstIndex n)) = 0) :
    aeval (entries (sectionMatrix T t * k)) (T.ξ (firstIndex n)) = t ∧ sectionAdjugateMul T (sectionMatrix T t * k) = k := by
  have hx : aeval (entries (sectionMatrix T t * k)) (T.ξ (firstIndex n)) = t := by
    rw [firstCoordinate_mul_eq_add T (sectionMatrix_mem_points T t) hk, hk0, firstCoordinate_sectionMatrix, add_zero]
  refine ⟨hx, ?_⟩
  rw [sectionAdjugateMul, hx, ← mul_assoc, (adjugate_sectionMatrix_mem_points T t).2.1, one_mul]

noncomputable def sectionMatrixGeneric : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  sectionMatrix T (T.ξ (firstIndex n))

noncomputable def sectionAdjugateMulGeneric : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  (sectionMatrixGeneric T).adjugate * genericMatrix

theorem sectionAdjugateMulGeneric_map_aeval {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (sectionAdjugateMulGeneric T).map (aeval (entries g)) = sectionAdjugateMul T g := by
  have ha : ((sectionMatrixGeneric T).adjugate).map (aeval (entries g)) = (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))).adjugate := by
    have := RingHom.map_adjugate (aeval (entries g)).toRingHom (sectionMatrixGeneric T)
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this, sectionMatrixGeneric, sectionMatrix_map]
  rw [sectionAdjugateMulGeneric, Matrix.map_mul, ha, genericMatrix_map_aeval_entries, sectionAdjugateMul]

theorem aeval_aeval_sectionAdjugateMulGeneric {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : aeval (entries g) (aeval (entries (sectionAdjugateMulGeneric T)) P) = aeval (entries (sectionAdjugateMul T g)) P := by
  rw [← aeval_entries_map, sectionAdjugateMulGeneric_map_aeval]

noncomputable def charOnSection (c : MvPolynomial (Fin m × Fin m) κ) : Polynomial κ :=
  aeval (entries (sectionMatrix T (Polynomial.X : Polynomial κ))) c

theorem aeval_sectionMatrix_eq_charOnSection (c : MvPolynomial (Fin m × Fin m) κ) {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entries (sectionMatrix T t)) c = Polynomial.aeval t (charOnSection T c) := by
  rw [charOnSection, ← aeval_entries_map, sectionMatrix_map, Polynomial.aeval_X]

end

end Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting
