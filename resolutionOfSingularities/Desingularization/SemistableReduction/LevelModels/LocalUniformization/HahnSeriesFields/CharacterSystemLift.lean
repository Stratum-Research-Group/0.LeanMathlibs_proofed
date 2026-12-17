import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.NormalizedCharacterSystem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueLift
open Set IntermediateField Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] [Algebra k₀ κ] [Algebra k₀ k]
  [hT : CoeffsInBaseField k₀ k κ] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}

theorem exists_lift_evalCharacter_system (p : ℕ) [Fact p.Prime] [CharP κ p] {e : ℕ} {a : Fin N → RealHahnSeriesField κ}
    (B : IntermediateField k₀ κ) (hBRF : B ≤ residueIntermediateField K a) (ψb : Fin e → Fin e ⊕ Fin e → κ[X])
    (Dv : Fin e → ℕ) (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (hB : ∀ l j, CoeffsMem (B : Set κ) (ψb l j))
    (h1 : IsUnit a₁) (h2 : IsUnit a₂) (hdeg : ∀ l j, (ψb l j).natDegree ≤ Dv l)
    (hlead : ∀ l j, (ψb l (Sum.inl j)).coeff (Dv l) = a₁ l j ^ p ^ Dv l ∧
      (ψb l (Sum.inr j)).coeff (Dv l) = a₂ l j ^ p ^ Dv l) (D : ℕ) (hD : ∀ l, Dv l ≤ D) :
    ∃ ψ : Fin e → Fin e ⊕ Fin e → (RealHahnSeriesField κ)[X],
      (∀ l j i, (ψ l j).coeff i ∈ adjoinParams K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
      (∀ l j, (ψ l j).natDegree ≤ D) ∧
      (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
      ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
      ∀ z : Fin e ⊕ Fin e → RealHahnSeriesField κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖evalCharacter p (ψ l) z‖ < 1) →
        ∀ l, evalCharacter p (ψb l) (fun i => (z i).coeff 0) = 0 := by
  obtain ⟨ψ', hB', hdeg', hinr, hdet, hzero⟩ := exists_normalized_evalCharacter_system p B ψb Dv a₁ a₂ hB h1 h2 hdeg hlead D hD
  have hs : ∀ l j i, liftResidue K a ((ψ' l j).coeff i) ∈ adjoinParams K a ∧ ‖liftResidue K a ((ψ' l j).coeff i)‖ ≤ 1 ∧
      (liftResidue K a ((ψ' l j).coeff i)).coeff 0 = (ψ' l j).coeff i :=
    fun l j i => liftResidue_mem_and_coeff_zero_eq (hBRF (hB' l j i))
  refine ⟨fun l j => liftPolynomial K a (ψ' l j), fun l j i => ?_, fun l j => ?_, fun l j => ?_, ?_,
    fun z hz hlt l => ?_⟩
  · rw [coeff_liftPolynomial]
    exact ⟨(hs l j i).1, (hs l j i).2.1⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_liftPolynomial, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg' l j) hn), liftResidue_zero]
  · dsimp only
    rw [coeff_liftPolynomial, hinr]
    split_ifs
    · exact liftResidue_one a
    · exact liftResidue_zero a
  · refine norm_det_eq_one_of_det_coeff_zero_ne_zero _ (fun l j => by rw [Matrix.of_apply, coeff_liftPolynomial]; exact (hs l _ D).2.1) ?_
    convert hdet using 3
    ext l j
    simp only [Matrix.of_apply, coeff_liftPolynomial, (hs l _ D).2.2]
  · refine hzero _ (fun l' => ?_) l
    have hc := norm_evalCharacter_le_one_and_coeff_zero p (fun j => liftPolynomial K a (ψ' l' j)) (ψ' l')
      (fun j i => by rw [coeff_liftPolynomial]; exact (hs l' j i).2.1)
      (fun j i => by rw [coeff_liftPolynomial]; exact (hs l' j i).2.2) z hz
    rw [← hc.2]
    exact (coeff_zero_eq_zero_iff hc.1).2 (hlt l')

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
