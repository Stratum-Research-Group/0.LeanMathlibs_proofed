import Desingularization.SemistableReduction.SeriesFamilies.FractionSubalgebra
import Desingularization.SemistableReduction.SeriesFamilies.GeneratedByImages
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}
  (A : Subalgebra k K) (B : Subalgebra k (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b)
  (φ : A →ₐ[k] K') (A' : Subalgebra k K') (ψ : K' →ₐ[k] MvPowerSeries σ K')

noncomputable def adjoinImageAndVariables : Subalgebra k (MvPowerSeries σ K') :=
  Algebra.adjoin k (Set.range (mapCoeffs A B hB φ) ∪ Set.range (fun a : A' => ψ a) ∪ Set.range (X : σ → MvPowerSeries σ K'))

lemma mapCoeffs_mem_adjoinImageAndVariables (b : B) : mapCoeffs A B hB φ b ∈ adjoinImageAndVariables A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, rfl⟩))

lemma apply_mem_adjoinImageAndVariables (a : A') : ψ a ∈ adjoinImageAndVariables A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))

lemma X_mem_adjoinImageAndVariables (i : σ) : (X i : MvPowerSeries σ K') ∈ adjoinImageAndVariables A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def mapCoeffsToAdjoin : B →+* adjoinImageAndVariables A B hB φ A' ψ :=
  (mapCoeffs A B hB φ).codRestrict (adjoinImageAndVariables A B hB φ A' ψ) (mapCoeffs_mem_adjoinImageAndVariables A B hB φ A' ψ)

noncomputable def evalToAdjoin : MvPolynomial σ A' →+* adjoinImageAndVariables A B hB φ A' ψ :=
  MvPolynomial.eval₂Hom ((ψ.toRingHom.comp A'.val.toRingHom).codRestrict (adjoinImageAndVariables A B hB φ A' ψ)
    (fun a => apply_mem_adjoinImageAndVariables A B hB φ A' ψ a)) (fun i => ⟨X i, X_mem_adjoinImageAndVariables A B hB φ A' ψ i⟩)

lemma evalToAdjoin_C (a : A') : (evalToAdjoin A B hB φ A' ψ (MvPolynomial.C a) : MvPowerSeries σ K') = ψ a := by
  simp [evalToAdjoin]

lemma evalToAdjoin_X (i : σ) : (evalToAdjoin A B hB φ A' ψ (MvPolynomial.X i) : MvPowerSeries σ K') = X i := by
  simp [evalToAdjoin]

lemma coe_mapCoeffsToAdjoin (b : B) : (mapCoeffsToAdjoin A B hB φ A' ψ b : MvPowerSeries σ K') = mapCoeffs A B hB φ b := rfl

lemma isGeneratedByImages_evalToAdjoin : IsGeneratedByImages (evalToAdjoin A B hB φ A' ψ) (mapCoeffsToAdjoin A B hB φ A' ψ) := by
  intro T hβ hs
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩
    · exact hβ b
    · have : (⟨ψ a, apply_mem_adjoinImageAndVariables A B hB φ A' ψ a⟩ : adjoinImageAndVariables A B hB φ A' ψ) = evalToAdjoin A B hB φ A' ψ (MvPolynomial.C a) :=
        Subtype.ext (evalToAdjoin_C A B hB φ A' ψ a).symm
      rw [this]; exact hs _
    · have : (⟨X i, X_mem_adjoinImageAndVariables A B hB φ A' ψ i⟩ : adjoinImageAndVariables A B hB φ A' ψ) = evalToAdjoin A B hB φ A' ψ (MvPolynomial.X i) :=
        Subtype.ext (evalToAdjoin_X A B hB φ A' ψ i).symm
      rw [this]; exact hs _
  | algebraMap r =>
    have : (⟨algebraMap k _ r, Subalgebra.algebraMap_mem _ r⟩ : adjoinImageAndVariables A B hB φ A' ψ) =
        evalToAdjoin A B hB φ A' ψ (MvPolynomial.C (algebraMap k A' r)) := by
      apply Subtype.ext
      rw [evalToAdjoin_C]
      exact (ψ.commutes r).symm
    rw [this]; exact hs _
  | add x y hx hy ihx ihy => exact T.add_mem ihx ihy
  | mul x y hx hy ihx ihy => exact T.mul_mem ihx ihy

end
end Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange
