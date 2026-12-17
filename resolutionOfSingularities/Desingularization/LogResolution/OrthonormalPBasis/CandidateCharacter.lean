import Desingularization.LogResolution.OrthonormalPBasis.ReducedSubstitution
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem unipotentCoordinateTower_aeval_entries (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R)
    (c : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entries (T.S.map (aeval x))) c = aeval x (aeval (entries T.S) c) := by
  rw [comp_aeval_apply]; rfl

theorem unipotentCoordinateTower_matrix_map_zero (T : UnipotentCoordinateTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    T.S.map (aeval (0 : Fin n → R)) = 1 := by
  have e : (aeval (0 : Fin n → R)) = (Algebra.ofId κ R).comp (aeval (0 : Fin n → κ)) := by
    rw [comp_aeval]; congr 1; funext i; simp
  ext a l
  have := congrArg (fun M => M a l) T.zero
  simp only [Matrix.map_apply] at this ⊢
  rw [e, AlgHom.comp_apply, this]
  by_cases hal : a = l <;> simp [Matrix.one_apply, hal]

theorem unipotentCoordinateTower_isLowerUnitriangular (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) :
    IsLowerUnitriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [T.ut.1 a], fun a l h => by simp [T.ut.2 a l h]⟩

noncomputable def genericMatrix (κ : Type u) [Field κ] (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a l => X (a, l)

theorem genericMatrix_map_aeval_entries {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericMatrix κ m).map (aeval (entries g)) = g := by
  ext a l; simp [genericMatrix, entries]

noncomputable def candidateCharacter {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (s : Fin r)
    (β : Fin m →₀ ℕ) : MvPolynomial (Fin m × Fin m) κ :=
  (reducedSubstitution G π (MvPolynomial (Fin m × Fin m) κ) (genericMatrix κ m) s).coeff β

theorem aeval_entries_candidateCharacter {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r)
    (β : Fin m →₀ ℕ) : aeval (entries g) (candidateCharacter G π s β) = (reducedSubstitution G π R g s).coeff β := by
  have := reducedSubstitution_map (G := G) (π := π) (aeval (entries g)) (genericMatrix κ m) s
  rw [genericMatrix_map_aeval_entries] at this
  rw [this, coeff_map]; rfl

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution
