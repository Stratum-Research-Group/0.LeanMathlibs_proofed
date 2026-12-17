import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.LiftingContext
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

noncomputable abbrev liftingBase (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Subfield (residueFieldKaehler w) := residueFieldAt w (⊥ : IntermediateField C Ω)

lemma exists_coeff_lift (y : liftingBase w C) : ∃ c : C, w (c : Ω) ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c : Ω) = y := by
  obtain ⟨a, ha, ha1, hr⟩ := exists_lift_residueField w (⊥ : IntermediateField C Ω) y.2
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
  exact ⟨c, ha1, hr⟩

open Classical in
noncomputable def liftConstant (y : liftingBase w C) : C := if y = 0 then 0 else Classical.choose (exists_coeff_lift y)

lemma coeffLift_zero : liftConstant (0 : liftingBase w C) = 0 := by simp [liftConstant]

lemma residue_coeffLift (y : liftingBase w C) : w (liftConstant y : Ω) ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (liftConstant y : Ω) = y := by
  unfold liftConstant
  split_ifs with h
  · subst h; exact ⟨by simp, by rw [ZeroMemClass.coe_zero, residue_eq_zero_of_lt w (by simp)]; rfl⟩
  · exact Classical.choose_spec (exists_coeff_lift y)

lemma coeffLift_eq_zero_iff (y : liftingBase w C) : liftConstant y = 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, coeffLift_zero]⟩
  have := (residue_coeffLift y).2
  rw [h, ZeroMemClass.coe_zero, residue_eq_zero_of_lt w (by simp)] at this
  exact Subtype.ext this.symm

variable {n : ℕ}

noncomputable def liftMvPolynomial (q : MvPolynomial (Fin n) (liftingBase w C)) : MvPolynomial (Fin n) C :=
  ∑ d ∈ q.support, MvPolynomial.monomial d (liftConstant (q.coeff d))

lemma coeff_mvPolynomialLift (q : MvPolynomial (Fin n) (liftingBase w C)) (d : Fin n →₀ ℕ) :
    (liftMvPolynomial q).coeff d = liftConstant (q.coeff d) := by
  classical
  rw [liftMvPolynomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, coeffLift_zero]

lemma mvPolynomialLift_zero : liftMvPolynomial (0 : MvPolynomial (Fin n) (liftingBase w C)) = 0 := by
  ext d; rw [coeff_mvPolynomialLift, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_zero_apply, coeffLift_zero]

lemma valuation_mvPolynomialLift_le (q : MvPolynomial (Fin n) (liftingBase w C)) (d : Fin n →₀ ℕ) :
    w (((liftMvPolynomial q).coeff d : C) : Ω) ≤ 1 := by rw [coeff_mvPolynomialLift]; exact (residue_coeffLift _).1

lemma support_mvPolynomialLift (q : MvPolynomial (Fin n) (liftingBase w C)) : (liftMvPolynomial q).support = q.support := by
  ext d; simp only [MvPolynomial.mem_support_iff, coeff_mvPolynomialLift, ne_eq, coeffLift_eq_zero_iff]

lemma residue_eval_mvPolynomialLift (W : Fin n → Ω) (hW1 : ∀ l, w (W l) ≤ 1) (q : MvPolynomial (Fin n) (liftingBase w C)) :
    w (evalWeight C W (liftMvPolynomial q)) ≤ 1 ∧
      Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (evalWeight C W (liftMvPolynomial q)) = MvPolynomial.aeval (fun l => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l)) q := by
  have h := TameExtensionCompatibility.ResidueReduction.residue_aeval_generators hW1 (liftMvPolynomial q) (valuation_mvPolynomialLift_le q)
  refine ⟨h.1, ?_⟩
  change TameExtensionCompatibility.ResidueReduction.residueMap w _ = _
  rw [h.2, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', support_mvPolynomialLift]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_mvPolynomialLift]
  have h2 := (residue_coeffLift (q.coeff d)).2
  change Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w _ * ∏ l, Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l) ^ d l = _
  rw [h2]; rfl

noncomputable def liftPolynomial (G : Polynomial (MvPolynomial (Fin n) (liftingBase w C))) :
    Polynomial (MvPolynomial (Fin n) C) :=
  ∑ i ∈ Finset.range (G.natDegree + 1), Polynomial.monomial i (liftMvPolynomial (G.coeff i))

lemma coeff_polynomialLift (G : Polynomial (MvPolynomial (Fin n) (liftingBase w C))) (i : ℕ) :
    (liftPolynomial G).coeff i = liftMvPolynomial (G.coeff i) := by
  classical
  rw [liftPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), mvPolynomialLift_zero]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
