import Desingularization.HahnEmbedding.NormalizedCharacterSystem
import Desingularization.SemistableReduction.EquivariantFamilies.ResidueLift
open Set IntermediateField Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem exists_integral_lift_of_coeffsMem (p : ℕ) [Fact p.Prime] [CharP κ p] {e : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (B : IntermediateField k κ) (hBRF : B ≤ residueFieldOfAdjoin K a) (ψb : Fin e → Fin e ⊕ Fin e → κ[X])
    (Dv : Fin e → ℕ) (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (hB : ∀ l j, Desingularization.AbsorbingWords.CoeffsMem (B : Set κ) (ψb l j))
    (h1 : IsUnit a₁) (h2 : IsUnit a₂) (hdeg : ∀ l j, (ψb l j).natDegree ≤ Dv l)
    (hlead : ∀ l j, (ψb l (Sum.inl j)).coeff (Dv l) = a₁ l j ^ p ^ Dv l ∧
      (ψb l (Sum.inr j)).coeff (Dv l) = a₂ l j ^ p ^ Dv l) (D : ℕ) (hD : ∀ l, Dv l ≤ D) :
    ∃ ψ : Fin e → Fin e ⊕ Fin e → (Desingularization.AbsorbingWords.RealHahnSeries κ)[X],
      (∀ l j i, (ψ l j).coeff i ∈ adjoinTuple K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
      (∀ l j, (ψ l j).natDegree ≤ D) ∧
      (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
      ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
      ∀ z : Fin e ⊕ Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖Desingularization.AbsorbingWords.characterEval p (ψ l) z‖ < 1) →
        ∀ l, Desingularization.AbsorbingWords.characterEval p (ψb l) (fun i => (z i).coeff 0) = 0 := by
  obtain ⟨ψ', hB', hdeg', hinr, hdet, hzero⟩ := Desingularization.AbsorbingWords.NormalizedCharacterSystem.exists_normalized_characterEval_system p B ψb Dv a₁ a₂ hB h1 h2 hdeg hlead D hD
  have hs : ∀ l j i, liftResidue K a ((ψ' l j).coeff i) ∈ adjoinTuple K a ∧ ‖liftResidue K a ((ψ' l j).coeff i)‖ ≤ 1 ∧
      (liftResidue K a ((ψ' l j).coeff i)).coeff 0 = (ψ' l j).coeff i :=
    fun l j i => liftResidue_mem_norm_le_coeff_zero (hBRF (hB' l j i))
  refine ⟨fun l j => liftCoeffs K a (ψ' l j), fun l j i => ?_, fun l j => ?_, fun l j => ?_, ?_,
    fun z hz hlt l => ?_⟩
  · rw [coeff_liftCoeffs]; exact ⟨(hs l j i).1, (hs l j i).2.1⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_liftCoeffs, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg' l j) hn), liftResidue_zero]
  · dsimp only
    rw [coeff_liftCoeffs, hinr]
    split_ifs
    · exact liftResidue_one a
    · exact liftResidue_zero a
  · refine norm_det_eq_one _ (fun l j => by rw [Matrix.of_apply, coeff_liftCoeffs]; exact (hs l _ D).2.1) ?_
    convert hdet using 3
    ext l j
    simp only [Matrix.of_apply, coeff_liftCoeffs, (hs l _ D).2.2]
  · refine hzero _ (fun l' => ?_) l
    have hc := norm_characterEval_le_one_and_coeff_zero p (fun j => liftCoeffs K a (ψ' l' j)) (ψ' l')
      (fun j i => by rw [coeff_liftCoeffs]; exact (hs l' j i).2.1)
      (fun j i => by rw [coeff_liftCoeffs]; exact (hs l' j i).2.2) z hz
    rw [← hc.2]
    exact (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one hc.1).2 (hlt l')

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
