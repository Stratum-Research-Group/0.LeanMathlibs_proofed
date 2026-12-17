import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GeneratedByMappedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}
  (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b)
  (φ : A →ₐ[vk.integer] K') (A' : Subalgebra vk.integer K') (ψ : K' →ₐ[vk.integer] MvPowerSeries σ K')

noncomputable def adjoinMapCoeffsAndVars : Subalgebra vk.integer (MvPowerSeries σ K') :=
  Algebra.adjoin vk.integer (Set.range (mapCoeffs A B hB φ) ∪ Set.range (fun a : A' => ψ a) ∪ Set.range (X : σ → MvPowerSeries σ K'))

lemma mapCoeffs_mem_adjoinMapCoeffsAndVars (b : B) : mapCoeffs A B hB φ b ∈ adjoinMapCoeffsAndVars A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, rfl⟩))

lemma apply_mem_adjoinMapCoeffsAndVars (a : A') : ψ a ∈ adjoinMapCoeffsAndVars A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))

lemma X_mem_adjoinMapCoeffsAndVars (i : σ) : (X i : MvPowerSeries σ K') ∈ adjoinMapCoeffsAndVars A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def mapCoeffsToAdjoin : B →+* adjoinMapCoeffsAndVars A B hB φ A' ψ :=
  (mapCoeffs A B hB φ).codRestrict (adjoinMapCoeffsAndVars A B hB φ A' ψ) (mapCoeffs_mem_adjoinMapCoeffsAndVars A B hB φ A' ψ)

noncomputable def polynomialToAdjoin : MvPolynomial σ A' →+* adjoinMapCoeffsAndVars A B hB φ A' ψ :=
  MvPolynomial.eval₂Hom ((ψ.toRingHom.comp A'.val.toRingHom).codRestrict (adjoinMapCoeffsAndVars A B hB φ A' ψ)
    (fun a => apply_mem_adjoinMapCoeffsAndVars A B hB φ A' ψ a)) (fun i => ⟨X i, X_mem_adjoinMapCoeffsAndVars A B hB φ A' ψ i⟩)

lemma polynomialToAdjoin_C (a : A') : (polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.C a) : MvPowerSeries σ K') = ψ a := by
  simp [polynomialToAdjoin]

lemma polynomialToAdjoin_X (i : σ) : (polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.X i) : MvPowerSeries σ K') = X i := by
  simp [polynomialToAdjoin]

lemma coe_mapCoeffsToAdjoin (b : B) : (mapCoeffsToAdjoin A B hB φ A' ψ b : MvPowerSeries σ K') = mapCoeffs A B hB φ b := rfl

lemma isGeneratedByMapCoeffsAndPolynomials_polynomialToAdjoin : IsGeneratedByMapCoeffsAndPolynomials (polynomialToAdjoin A B hB φ A' ψ) (mapCoeffsToAdjoin A B hB φ A' ψ) := by
  intro T hβ hs
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩
    · exact hβ b
    · have : (⟨ψ a, apply_mem_adjoinMapCoeffsAndVars A B hB φ A' ψ a⟩ : adjoinMapCoeffsAndVars A B hB φ A' ψ) = polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.C a) :=
        Subtype.ext (polynomialToAdjoin_C A B hB φ A' ψ a).symm
      rw [this]; exact hs _
    · have : (⟨X i, X_mem_adjoinMapCoeffsAndVars A B hB φ A' ψ i⟩ : adjoinMapCoeffsAndVars A B hB φ A' ψ) = polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.X i) :=
        Subtype.ext (polynomialToAdjoin_X A B hB φ A' ψ i).symm
      rw [this]; exact hs _
  | algebraMap r =>
    have : (⟨algebraMap vk.integer _ r, Subalgebra.algebraMap_mem _ r⟩ : adjoinMapCoeffsAndVars A B hB φ A' ψ) =
        polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.C (algebraMap vk.integer A' r)) := by
      apply Subtype.ext
      rw [polynomialToAdjoin_C]
      exact (ψ.commutes r).symm
    rw [this]; exact hs _
  | add x y hx hy ihx ihy => exact T.add_mem ihx ihy
  | mul x y hx hy ihx ihy => exact T.mul_mem ihx ihy

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange
