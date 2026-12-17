import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.CharacterWeight
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem eval_sequence (T : Tower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R)
    (c : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entry (T.S.map (aeval x))) c = aeval x (aeval (entry T.S) c) := by
  rw [comp_aeval_apply]; rfl

theorem sequence_zero (T : Tower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    T.S.map (aeval (0 : Fin n → R)) = 1 := by
  have e : (aeval (0 : Fin n → R)) = (Algebra.ofId κ R).comp (aeval (0 : Fin n → κ)) := by
    rw [comp_aeval]; congr 1; funext i; simp
  ext a l
  have := congrArg (fun M => M a l) T.zero
  simp only [Matrix.map_apply] at this ⊢
  rw [e, AlgHom.comp_apply, this]
  by_cases hal : a = l <;> simp [Matrix.one_apply, hal]

theorem sequence_isUnit (T : Tower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) :
    IsUpperTriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [T.ut.1 a], fun a l h => by simp [T.ut.2 a l h]⟩

noncomputable def generator (κ : Type u) [Field κ] (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a l => X (a, l)

theorem map_X {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (generator κ m).map (aeval (entry g)) = g := by
  ext a l; simp [generator, entry]

noncomputable def coefficient {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (s : Fin r)
    (β : Fin m →₀ ℕ) : MvPolynomial (Fin m × Fin m) κ :=
  (weight G π (MvPolynomial (Fin m × Fin m) κ) (generator κ m) s).coeff β

theorem eval_generator {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r)
    (β : Fin m →₀ ℕ) : aeval (entry g) (coefficient G π s β) = (weight G π R g s).coeff β := by
  have h := apply_natCast (G := G) (π := π) (aeval (entry g)) (generator κ m) s
  rw [map_X] at h
  rw [h, coeff_map]; rfl

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration
