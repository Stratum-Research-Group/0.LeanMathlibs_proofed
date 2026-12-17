import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.UnitBallSubring
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def matrixLinearForm {R : Type*} [CommRing R] {e : ℕ} (N : Matrix (Fin e) (Fin e) R) (l : Fin e) :
    MvPolynomial (Fin e) R := ∑ j, C (N l j) * X j

theorem bind₁_matrixLinearForm_eq_mul {R : Type*} [CommRing R] {e : ℕ} (A B : Matrix (Fin e) (Fin e) R) (l : Fin e) :
    bind₁ (matrixLinearForm B) (matrixLinearForm A l) = matrixLinearForm (A * B) l := by
  simp only [matrixLinearForm, map_sum, map_mul, bind₁_C_right, bind₁_X_right, Finset.mul_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (mul_assoc _ _ _).symm

theorem matrixLinearForm_one {R : Type*} [CommRing R] {e : ℕ} (l : Fin e) : matrixLinearForm (1 : Matrix (Fin e) (Fin e) R) l = X l := by
  classical
  simp only [matrixLinearForm, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem map_matrixLinearForm {R S : Type*} [CommRing R] [CommRing S] {e : ℕ} (f : R →+* S) (N : Matrix (Fin e) (Fin e) R)
    (l : Fin e) : map f (matrixLinearForm N l) = matrixLinearForm (f.mapMatrix N) l := by
  simp [matrixLinearForm, map_sum]

theorem bind₁_matrixLinearForm_coeff_mem_and_exists_one_le_norm {e : ℕ} (A : Subring Ω) (hA : ∀ x ∈ A, ‖x‖ ≤ 1) (N Ni : Matrix (Fin e) (Fin e) Ω)
    (hN : ∀ i j, N i j ∈ A) (hNi : ∀ i j, Ni i j ∈ A) (hNN : N * Ni = 1) (P : MvPolynomial (Fin e) Ω)
    (hP : ∀ d, P.coeff d ∈ A) (d₀ : Fin e →₀ ℕ) (hd₀ : 1 ≤ ‖P.coeff d₀‖) :
    (∀ d, (bind₁ (matrixLinearForm N) P).coeff d ∈ A) ∧ ∃ d₁, 1 ≤ ‖(bind₁ (matrixLinearForm N) P).coeff d₁‖ := by
  obtain ⟨P₀, rfl⟩ := exists_map_subtype_eq_of_coeff_mem A P hP
  let N₀ : Matrix (Fin e) (Fin e) A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  let Ni₀ : Matrix (Fin e) (Fin e) A := Matrix.of fun i j => ⟨Ni i j, hNi i j⟩
  have hN₀ : A.subtype.mapMatrix N₀ = N := by ext i j; rfl
  have hNi₀ : A.subtype.mapMatrix Ni₀ = Ni := by ext i j; rfl
  have h1 : N₀ * Ni₀ = 1 := by
    apply Matrix.map_injective (f := A.subtype) Subtype.val_injective
    change A.subtype.mapMatrix (N₀ * Ni₀) = A.subtype.mapMatrix 1
    rw [map_mul, map_one, hN₀, hNi₀, hNN]
  have hR : bind₁ (matrixLinearForm N) (map A.subtype P₀) = map A.subtype (bind₁ (matrixLinearForm N₀) P₀) := by
    have hf : (fun i => map A.subtype (matrixLinearForm N₀ i)) = matrixLinearForm N := funext fun l => by rw [map_matrixLinearForm, hN₀]
    rw [map_bind₁, hf]
  have hinv : bind₁ (matrixLinearForm Ni₀) (bind₁ (matrixLinearForm N₀) P₀) = P₀ := by
    rw [bind₁_bind₁]
    simp_rw [bind₁_matrixLinearForm_eq_mul, h1, matrixLinearForm_one]
    rw [bind₁_X_left]; rfl
  rw [hR]
  refine ⟨fun d => by rw [coeff_map]; exact (coeff d (bind₁ (matrixLinearForm N₀) P₀)).2, ?_⟩
  by_contra hne
  push Not at hne
  have hz : map (Ideal.Quotient.mk (normLtOneIdeal A hA)) (bind₁ (matrixLinearForm N₀) P₀) = 0 := by
    ext d
    rw [coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem, mem_normLtOneIdeal]
    have := hne d
    rwa [coeff_map] at this
  have hz2 : map (Ideal.Quotient.mk (normLtOneIdeal A hA)) P₀ = 0 := by
    rw [← hinv, map_bind₁, hz, map_zero]
  have : P₀.coeff d₀ ∈ normLtOneIdeal A hA := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hz2, MvPolynomial.coeff_zero_apply]
  rw [coeff_map] at hd₀
  exact absurd hd₀ (not_le.2 this)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
