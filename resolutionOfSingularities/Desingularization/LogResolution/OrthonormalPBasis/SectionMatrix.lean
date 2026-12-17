import Desingularization.LogResolution.OrthonormalPBasis.AdditivePolynomialCoeffs
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem map_map_aeval {σ : Type} {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R]
    [Algebra κ R] (M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)) (y : σ → B) (φ : B →ₐ[κ] R) :
    (M.map (aeval y)).map φ = M.map (aeval fun i => φ (y i)) := by
  ext a b
  simp only [Matrix.map_apply]
  rw [← AlgHom.comp_apply, comp_aeval]

noncomputable def genericMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a b => X (a, b)

theorem genericMatrix_map_aeval {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericMatrix (κ := κ)).map (aeval (entries g)) = g := by
  ext a b; simp [genericMatrix, entries]

variable {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n))

def firstIndex (n : ℕ) : Fin (1 + n) := Fin.castAdd n 0

noncomputable def sectionMatrix {R : Type u} [CommRing R] [Algebra κ R] (t : R) : Matrix (Fin m) (Fin m) R :=
  T.S.map (aeval (Pi.single (firstIndex n) t))

theorem sectionMatrix_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (t : B) : (sectionMatrix T t).map φ = sectionMatrix T (φ t) := by
  rw [sectionMatrix, sectionMatrix, map_map_aeval]
  have hf : (fun i : Fin (1 + n) => φ ((Pi.single (firstIndex n) t : Fin (1 + n) → B) i)) =
      Pi.single (firstIndex n) (φ t) := by
    funext i
    by_cases h : i = firstIndex n
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [hf]

theorem sectionMatrix_mem_points {R : Type u} [CommRing R] [Algebra κ R] (t : R) : sectionMatrix T t ∈ T.points R := matrix_map_aeval_mem_points T _

theorem coord_firstIndex_sectionMatrix {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entries (sectionMatrix T t)) (T.ξ (firstIndex n)) = t := by
  rw [sectionMatrix, aeval_entries_matrix_map_aeval_coord]; simp

theorem sectionMatrix_zero (R : Type u) [CommRing R] [Algebra κ R] : sectionMatrix T (0 : R) = 1 := by
  rw [sectionMatrix, Pi.single_zero]; exact matrix_map_aeval_zero T R

theorem coord_firstIndex_mul {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) :
    aeval (entries (g * g')) (T.ξ (firstIndex n)) = aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n)) :=
  (coord_mul_eq_add_of_forall_lt_eq_zero T hg hg' (firstIndex n) (fun l hl => absurd hl (by simp [firstIndex, Fin.lt_def]))).2

theorem isCharacter_coord_firstIndex : T.IsCharacter (T.ξ (firstIndex n)) := fun _ _ _ _ hg _ hg' => coord_firstIndex_mul T hg hg'

theorem adjugate_sectionMatrix_mem_points_and_inverse {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    (sectionMatrix T t).adjugate ∈ T.points R ∧ (sectionMatrix T t).adjugate * sectionMatrix T t = 1 ∧
      sectionMatrix T t * (sectionMatrix T t).adjugate = 1 := by
  have hd : (sectionMatrix T t).det = 1 := det_eq_one_of_isLowerUnitriangular (isLowerUnitriangular_of_mem_points T (sectionMatrix_mem_points T t))
  have h1 : (sectionMatrix T t).adjugate * sectionMatrix T t = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
  have h2 : sectionMatrix T t * (sectionMatrix T t).adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  obtain ⟨h, hh, hs, -⟩ := exists_inverse_mem_points T (sectionMatrix_mem_points T t)
  have : (sectionMatrix T t).adjugate = h := by
    calc (sectionMatrix T t).adjugate = (sectionMatrix T t).adjugate * (sectionMatrix T t * h) := by rw [hs, mul_one]
      _ = h := by rw [← mul_assoc, h1, one_mul]
  exact ⟨this ▸ hh, h1, h2⟩

noncomputable def normalizedMatrix {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))).adjugate * g

theorem normalizedMatrix_mem_points_and_coord_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : normalizedMatrix T g ∈ T.points R ∧ aeval (entries (normalizedMatrix T g)) (T.ξ (firstIndex n)) = 0 := by
  set t := aeval (entries g) (T.ξ (firstIndex n))
  obtain ⟨ha, h1, -⟩ := adjugate_sectionMatrix_mem_points_and_inverse T t
  refine ⟨mul_mem T ha hg, ?_⟩
  have e1 := coord_firstIndex_mul T ha (sectionMatrix_mem_points T t)
  rw [h1, aeval_entries_one_eq_zero_of_isCharacter T (isCharacter_coord_firstIndex T), coord_firstIndex_sectionMatrix] at e1
  rw [normalizedMatrix, coord_firstIndex_mul T ha hg]
  rw [← neg_eq_of_add_eq_zero_left e1.symm]
  simp [t]

theorem eq_sectionMatrix_mul_normalizedMatrix {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    g = sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n))) * normalizedMatrix T g := by
  rw [normalizedMatrix, ← mul_assoc, (adjugate_sectionMatrix_mem_points_and_inverse T _).2.2, one_mul]

theorem normalizedMatrix_eq_self_of_coord_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (h : aeval (entries g) (T.ξ (firstIndex n)) = 0) : normalizedMatrix T g = g := by
  rw [normalizedMatrix, h, sectionMatrix_zero, Matrix.adjugate_one, one_mul]

theorem normalizedMatrix_sectionMatrix_mul {R : Type u} [CommRing R] [Algebra κ R] (t : R) {k : Matrix (Fin m) (Fin m) R}
    (hk : k ∈ T.points R) (hk0 : aeval (entries k) (T.ξ (firstIndex n)) = 0) :
    aeval (entries (sectionMatrix T t * k)) (T.ξ (firstIndex n)) = t ∧ normalizedMatrix T (sectionMatrix T t * k) = k := by
  have hx : aeval (entries (sectionMatrix T t * k)) (T.ξ (firstIndex n)) = t := by
    rw [coord_firstIndex_mul T (sectionMatrix_mem_points T t) hk, hk0, coord_firstIndex_sectionMatrix, add_zero]
  refine ⟨hx, ?_⟩
  rw [normalizedMatrix, hx, ← mul_assoc, (adjugate_sectionMatrix_mem_points_and_inverse T t).2.1, one_mul]

noncomputable def genericSectionMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  sectionMatrix T (T.ξ (firstIndex n))

noncomputable def genericNormalizedMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  (genericSectionMatrix T).adjugate * genericMatrix

theorem genericNormalizedMatrix_map_aeval {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericNormalizedMatrix T).map (aeval (entries g)) = normalizedMatrix T g := by
  have ha : ((genericSectionMatrix T).adjugate).map (aeval (entries g)) = (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))).adjugate := by
    have := RingHom.map_adjugate (aeval (entries g)).toRingHom (genericSectionMatrix T)
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this, genericSectionMatrix, sectionMatrix_map]
  rw [genericNormalizedMatrix, Matrix.map_mul, ha, genericMatrix_map_aeval, normalizedMatrix]

theorem aeval_entries_aeval_genericNormalizedMatrix {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : aeval (entries g) (aeval (entries (genericNormalizedMatrix T)) P) = aeval (entries (normalizedMatrix T g)) P := by
  rw [← aeval_entries_map, genericNormalizedMatrix_map_aeval]

noncomputable def charOnSection (c : MvPolynomial (Fin m × Fin m) κ) : Polynomial κ :=
  aeval (entries (sectionMatrix T (Polynomial.X : Polynomial κ))) c

theorem aeval_entries_sectionMatrix_eq_charOnSection (c : MvPolynomial (Fin m × Fin m) κ) {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entries (sectionMatrix T t)) c = Polynomial.aeval t (charOnSection T c) := by
  rw [charOnSection, ← aeval_entries_map, sectionMatrix_map, Polynomial.aeval_X]

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting
