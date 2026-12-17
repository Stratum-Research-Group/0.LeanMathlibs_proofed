import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.LipschitzEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω}
  {W : Fin s → Ω} {θ : Ω}

theorem coe_map_apply (A : MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C)) :
    (((TameExtensionCompatibility.ResidueReduction.residueFieldHom w C W θ A : TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w) =
      MvPolynomial.aeval (BaseValuationRing w W) A := by
  change (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val ((TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ).val (TameExtensionCompatibility.ResidueReduction.residueFieldHom w C W θ A)) = _
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, TameExtensionCompatibility.ResidueReduction.residueFieldHom, MvPolynomial.comp_aeval]
  rfl

theorem exists_factor (hsh : IsSemistableShape w C x W θ) : ∃ (m : ℕ) (G : Polynomial (MvPolynomial (Fin s) (valuationRing C w))),
    G.natDegree = m ∧ 0 < m ∧ w (MvPolynomial.aeval W G.leadingCoeff) = 1 ∧
    (∀ n, w (MvPolynomial.aeval W (G.coeff n)) ≤ 1) ∧
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval θ) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval θ) = 1 ∧ residueIndependence w C W θ m := by
  classical
  have hW : ∀ l, w (W l) ≤ 1 := fun l => (valuation_lift_eq_one hsh l).le
  have hθ1 : w θ ≤ 1 := hsh.2.2.1.1
  set gb : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ := TameExtensionCompatibility.ResidueReduction.uniformizerImage w C W θ with hgb
  have hsep : (minpoly (TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) gb).Separable := TameExtensionCompatibility.ResidueReduction.isSeparable_residueField hsh gb
  have hint : IsIntegral (TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) gb := (TameExtensionCompatibility.ResidueReduction.isSeparable_residueField hsh gb).isIntegral
  set μ := minpoly (TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) gb with hμ
  have hmpos : 0 < μ.natDegree := minpoly.natDegree_pos hint
  have hmonic : μ.Monic := minpoly.monic hint
  have hroot : Polynomial.aeval gb μ = 0 := minpoly.aeval _ _
  have hder : Polynomial.aeval gb (derivative μ) ≠ 0 := hsep.aeval_derivative_ne_zero hroot
  set N := μ.natDegree + 1 with hN
  let cf : ℕ → TameExtensionCompatibility.ResidueReduction.residueField w := fun n => (((μ.coeff n : TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w)
  obtain ⟨D, hD0, hA⟩ := exists_denominator cf (fun n => fractionField_adjoin_eq (μ.coeff n)) (Finset.range N)
  choose! A hA' using hA
  choose q hq1 hqr using fun n => exists_lift (C := C) hW (A n)
  have hsum : ((Polynomial.aeval gb μ : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w) =
      ∑ n ∈ Finset.range N, cf n * TameExtensionCompatibility.ResidueReduction.residueMap w θ ^ n := by
    rw [Polynomial.aeval_eq_sum_range]
    change (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    rfl
  have hdsum : ((Polynomial.aeval gb (derivative μ) : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w) =
      ∑ n ∈ Finset.range N, cf n * (n : TameExtensionCompatibility.ResidueReduction.residueField w) * TameExtensionCompatibility.ResidueReduction.residueMap w θ ^ (n - 1) := by
    have hμs : derivative μ = ∑ n ∈ Finset.range N,
        Polynomial.monomial (n - 1) (μ.coeff n * (n : TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ)) := by
      conv_lhs => rw [as_sum_range' μ N (Nat.lt_succ_self _)]
      rw [map_sum]
      simp only [derivative_monomial]
    rw [hμs, map_sum]
    change (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [aeval_monomial, map_mul, map_pow, map_natCast]
    rfl
  set G : Polynomial (MvPolynomial (Fin s) (valuationRing C w)) := ∑ n ∈ Finset.range N, Polynomial.monomial n (q n) with hG
  have hcoef : ∀ k, G.coeff k = if k < N then q k else 0 := by
    intro k
    simp only [hG, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
  have hcf : cf μ.natDegree = 1 := by
    simp only [cf]
    rw [hmonic.coeff_natDegree]
    rfl
  have hres_top : TameExtensionCompatibility.ResidueReduction.residueMap w (MvPolynomial.aeval W (q μ.natDegree)) = MvPolynomial.aeval (BaseValuationRing w W) D := by
    rw [hqr, hA' _ (Finset.mem_range.2 (Nat.lt_succ_self _)), hcf, mul_one]
  have hqm1 : w (MvPolynomial.aeval W (q μ.natDegree)) = 1 :=
    TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero (hq1 _) (by rw [hres_top]; exact hD0)
  have hqm0 : q μ.natDegree ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at hqm1
    exact zero_ne_one hqm1
  have hdeg : G.natDegree = μ.natDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoef, if_neg (by omega)]
    · rw [hcoef, if_pos (Nat.lt_succ_self _)]
      exact hqm0
  have hlc : G.leadingCoeff = q μ.natDegree := by
    rw [Polynomial.leadingCoeff, hdeg, hcoef, if_pos (Nat.lt_succ_self _)]
  refine ⟨μ.natDegree, G, hdeg, hmpos, by rw [hlc]; exact hqm1, fun n => ?_, ?_, ?_, ?_⟩
  · rw [hcoef]
    split_ifs
    · exact hq1 n
    · simp
  · rw [hG, eval_definingPolynomial]
    have hterm : ∀ n ∈ Finset.range N, w (MvPolynomial.aeval W (q n) * θ ^ n) ≤ 1 := fun n _ =>
      TameExtensionCompatibility.ResidueReduction.le_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_pow hθ1 n)
    refine (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (TameExtensionCompatibility.ResidueReduction.le_sum _ _ hterm)).1 ?_
    rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm]
    have ht : ∀ n ∈ Finset.range N, TameExtensionCompatibility.ResidueReduction.residueMap w (MvPolynomial.aeval W (q n) * θ ^ n) =
        MvPolynomial.aeval (BaseValuationRing w W) D * (cf n * TameExtensionCompatibility.ResidueReduction.residueMap w θ ^ n) := fun n hn => by
      rw [TameExtensionCompatibility.ResidueReduction.residue_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_pow hθ1 n), TameExtensionCompatibility.ResidueReduction.residue_pow hθ1, hqr n, hA' n hn, mul_assoc]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← hsum, hroot]
    simp
  · rw [hG, eval_derivative_definingPolynomial]
    have hterm : ∀ n ∈ Finset.range N, w (MvPolynomial.aeval W (q n) * (n : Ω) * θ ^ (n - 1)) ≤ 1 :=
      fun n _ => TameExtensionCompatibility.ResidueReduction.le_mul (TameExtensionCompatibility.ResidueReduction.le_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_natCast (w := w) n)) (TameExtensionCompatibility.ResidueReduction.le_pow hθ1 _)
    refine TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero (TameExtensionCompatibility.ResidueReduction.le_sum _ _ hterm) ?_
    rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm]
    have ht : ∀ n ∈ Finset.range N, TameExtensionCompatibility.ResidueReduction.residueMap w (MvPolynomial.aeval W (q n) * (n : Ω) * θ ^ (n - 1)) =
        MvPolynomial.aeval (BaseValuationRing w W) D * (cf n * (n : TameExtensionCompatibility.ResidueReduction.residueField w) * TameExtensionCompatibility.ResidueReduction.residueMap w θ ^ (n - 1)) := fun n hn => by
      rw [TameExtensionCompatibility.ResidueReduction.residue_mul (TameExtensionCompatibility.ResidueReduction.le_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_natCast (w := w) n)) (TameExtensionCompatibility.ResidueReduction.le_pow hθ1 _),
        TameExtensionCompatibility.ResidueReduction.residue_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_natCast (w := w) n), TameExtensionCompatibility.ResidueReduction.residue_pow hθ1, TameExtensionCompatibility.ResidueReduction.residue_natCast (w := w),
        hqr n, hA' n hn]
      ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← hdsum]
    exact mul_ne_zero hD0 fun h => hder (Subtype.ext h)
  · intro a ha i
    have hli := linearIndependent_pow (K := TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) gb
    have key := Fintype.linearIndependent_iff.1 hli (fun j => TameExtensionCompatibility.ResidueReduction.residueFieldHom w C W θ (a j)) ?_ i
    · rw [← coe_map_apply (θ := θ), key]
      rfl
    · apply Subtype.val_injective
      change (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val (∑ j, _) = (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val 0
      rw [map_sum, map_zero, ← ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow, ← coe_map_apply (θ := θ)]
      rfl

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
