import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AdditivePolynomialCoefficients
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem map_aeval_map {σ : Type} {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R]
    [Algebra κ R] (M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)) (y : σ → B) (φ : B →ₐ[κ] R) :
    (M.map (aeval y)).map φ = M.map (aeval fun i => φ (y i)) := by
  ext a b
  simp only [Matrix.map_apply]
  rw [← AlgHom.comp_apply, comp_aeval]

noncomputable def generator : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a b => X (a, b)

theorem generator_map {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (generator (κ := κ)).map (aeval (entry g)) = g := by
  ext a b
  simp [generator, entry]

variable {n : ℕ} (T : Tower κ m (1 + n))

def initialBasisVector (n : ℕ) : Fin (1 + n) := Fin.castAdd n 0

noncomputable def splittingSection {R : Type u} [CommRing R] [Algebra κ R] (t : R) : Matrix (Fin m) (Fin m) R :=
  T.S.map (aeval (Pi.single (initialBasisVector n) t))

theorem sigma_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (t : B) : (splittingSection T t).map φ = splittingSection T (φ t) := by
  rw [splittingSection, splittingSection, map_aeval_map]
  have hf : (fun i : Fin (1 + n) => φ ((Pi.single (initialBasisVector n) t : Fin (1 + n) → B) i)) =
      Pi.single (initialBasisVector n) (φ t) := by
    funext i
    by_cases h : i = initialBasisVector n
    · subst h
      simp
    · simp [Pi.single_apply, h]
  rw [hf]

theorem sigma_mem {R : Type u} [CommRing R] [Algebra κ R] (t : R) : splittingSection T t ∈ T.image R := set_mem T _

theorem firstCoord_sigma {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entry (splittingSection T t)) (T.ξ (initialBasisVector n)) = t := by
  rw [splittingSection, coord_set]
  simp

theorem sigma_zero (R : Type u) [CommRing R] [Algebra κ R] : splittingSection T (0 : R) = 1 := by
  rw [splittingSection, Pi.single_zero]
  exact set_zero T R

theorem firstCoord_add {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.image R) (hg' : g' ∈ T.image R) :
    aeval (entry (g * g')) (T.ξ (initialBasisVector n)) = aeval (entry g) (T.ξ (initialBasisVector n)) + aeval (entry g') (T.ξ (initialBasisVector n)) :=
  (mul_coord T hg hg' (initialBasisVector n) (fun l hl => absurd hl (by simp [initialBasisVector, Fin.lt_def]))).2

theorem firstCoord_charP : T.IsCharacteristic (T.ξ (initialBasisVector n)) := fun _ _ _ _ hg _ hg' => firstCoord_add T hg hg'

theorem adjoin_sigma {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    (splittingSection T t).adjugate ∈ T.image R ∧ (splittingSection T t).adjugate * splittingSection T t = 1 ∧
      splittingSection T t * (splittingSection T t).adjugate = 1 := by
  have hd : (splittingSection T t).det = 1 := det_upperTriangular (of_mem T (sigma_mem T t))
  have h1 : (splittingSection T t).adjugate * splittingSection T t = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
  have h2 : splittingSection T t * (splittingSection T t).adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  obtain ⟨h, hh, hs, -⟩ := inv_mem T (sigma_mem T t)
  have : (splittingSection T t).adjugate = h := by
    calc (splittingSection T t).adjugate = (splittingSection T t).adjugate * (splittingSection T t * h) := by rw [hs, mul_one]
      _ = h := by rw [← mul_assoc, h1, one_mul]
  exact ⟨this ▸ hh, h1, h2⟩

noncomputable def splittingMap {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  (splittingSection T (aeval (entry g) (T.ξ (initialBasisVector n)))).adjugate * g

theorem firstGenerator_mem {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.image R) : splittingMap T g ∈ T.image R ∧ aeval (entry (splittingMap T g)) (T.ξ (initialBasisVector n)) = 0 := by
  set t := aeval (entry g) (T.ξ (initialBasisVector n))
  obtain ⟨ha, h1, -⟩ := adjoin_sigma T t
  refine ⟨mul_mem T ha hg, ?_⟩
  have e1 := firstCoord_add T ha (sigma_mem T t)
  rw [h1, charpoly_one T (firstCoord_charP T), firstCoord_sigma] at e1
  rw [splittingMap, firstCoord_add T ha hg]
  rw [← neg_eq_of_add_eq_zero_left e1.symm]
  simp [t]

theorem eq_sigma_firstGenerator {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    g = splittingSection T (aeval (entry g) (T.ξ (initialBasisVector n))) * splittingMap T g := by
  rw [splittingMap, ← mul_assoc, (adjoin_sigma T _).2.2, one_mul]

theorem firstGenerator_of_firstCoord_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (h : aeval (entry g) (T.ξ (initialBasisVector n)) = 0) : splittingMap T g = g := by
  rw [splittingMap, h, sigma_zero, Matrix.adjugate_one, one_mul]

theorem firstGenerator_sigma_mul {R : Type u} [CommRing R] [Algebra κ R] (t : R) {k : Matrix (Fin m) (Fin m) R}
    (hk : k ∈ T.image R) (hk0 : aeval (entry k) (T.ξ (initialBasisVector n)) = 0) :
    aeval (entry (splittingSection T t * k)) (T.ξ (initialBasisVector n)) = t ∧ splittingMap T (splittingSection T t * k) = k := by
  have hx : aeval (entry (splittingSection T t * k)) (T.ξ (initialBasisVector n)) = t := by
    rw [firstCoord_add T (sigma_mem T t) hk, hk0, firstCoord_sigma, add_zero]
  refine ⟨hx, ?_⟩
  rw [splittingMap, hx, ← mul_assoc, (adjoin_sigma T t).2.1, one_mul]

noncomputable def algebraSection : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  splittingSection T (T.ξ (initialBasisVector n))

noncomputable def splittingSubgroup : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  (algebraSection T).adjugate * generator

theorem firstPolynomial_map {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (splittingSubgroup T).map (aeval (entry g)) = splittingMap T g := by
  have ha : ((algebraSection T).adjugate).map (aeval (entry g)) = (splittingSection T (aeval (entry g) (T.ξ (initialBasisVector n)))).adjugate := by
    have := RingHom.map_adjugate (aeval (entry g)).toRingHom (algebraSection T)
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this, algebraSection, sigma_map]
  rw [splittingSubgroup, Matrix.map_mul, ha, generator_map, splittingMap]

theorem eval_firstPolynomial {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : aeval (entry g) (aeval (entry (splittingSubgroup T)) P) = aeval (entry (splittingMap T g)) P := by
  rw [← eval_map, firstPolynomial_map]

noncomputable def primeCoefficient (c : MvPolynomial (Fin m × Fin m) κ) : Polynomial κ :=
  aeval (entry (splittingSection T (Polynomial.X : Polynomial κ))) c

theorem sigma_const (c : MvPolynomial (Fin m × Fin m) κ) {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entry (splittingSection T t)) c = Polynomial.aeval t (primeCoefficient T c) := by
  rw [primeCoefficient, ← eval_map, sigma_map, Polynomial.aeval_X]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting
