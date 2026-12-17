import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorAlgebraicIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MapToExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] {M : ℕ}

def adjoinCoords (A : Subalgebra Λ K) (w : Fin M → K₁) : Subalgebra Λ K₁ :=
  Algebra.adjoin Λ ((mapToExtensionField (K' := K₁) A : Set K₁) ∪ Set.range w)

noncomputable def evalCoords (A : Subalgebra Λ K) (w : Fin M → K₁) : MvPolynomial (Fin M) A →+* K₁ :=
  eval₂Hom ((algebraMap K K₁).comp A.val.toRingHom) w

theorem evalCoords_C (A : Subalgebra Λ K) (w : Fin M → K₁) (a : A) : evalCoords A w (C a) = algebraMap K K₁ a := by
  simp [evalCoords]

theorem evalCoords_X (A : Subalgebra Λ K) (w : Fin M → K₁) (i : Fin M) : evalCoords A w (X i) = w i := by
  simp [evalCoords]

theorem evalCoords_mem_adjoinCoords (A : Subalgebra Λ K) (w : Fin M → K₁) (q : MvPolynomial (Fin M) A) :
    evalCoords A w q ∈ adjoinCoords A w := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [evalCoords_C]
    exact Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨a, a.2, rfl⟩))
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, evalCoords_X]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_evalCoords_eq (A : Subalgebra Λ K) (w : Fin M → K₁) {b : K₁} (hb : b ∈ adjoinCoords A w) :
    ∃ q, evalCoords A w q = b := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := mem_mapToExtensionField.1 hx
      exact ⟨C ⟨a, ha⟩, evalCoords_C A w _⟩
    · exact ⟨X i, evalCoords_X A w i⟩
  | algebraMap r =>
    refine ⟨C (algebraMap Λ A r), ?_⟩
    rw [evalCoords_C, IsScalarTower.algebraMap_apply Λ K K₁]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, map_mul _ _ _⟩

theorem evalCoords_injective (A : Subalgebra Λ K) (w : Fin M → K₁) (hw : AlgebraicIndependent K w) :
    Function.Injective (evalCoords A w) := by
  have h : evalCoords A w = (aeval w : MvPolynomial (Fin M) K →ₐ[K] K₁).toRingHom.comp
      (MvPolynomial.map A.val.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalCoords]
    · intro i
      simp [evalCoords]
  rw [h]
  exact (show Function.Injective (aeval w : MvPolynomial (Fin M) K →ₐ[K] K₁) from hw).comp
    (MvPolynomial.map_injective _ Subtype.val_injective)
end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
