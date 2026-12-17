import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.ResiduePolynomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

lemma residue_eval_lift (p : Polynomial Ω) (q : Polynomial (residueFieldKaehler w)) (hc : ∀ i, w (p.coeff i) ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (p.coeff i) = q.coeff i)
    {θ : Ω} (hθ : w θ ≤ 1) : w (p.eval θ) ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (p.eval θ) = q.eval (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w θ) := by
  classical
  have hN : p.natDegree < max p.natDegree q.natDegree + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hN' : q.natDegree < max p.natDegree q.natDegree + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  rw [eval_eq_sum_range' hN, eval_eq_sum_range' hN']
  have hterm : ∀ i ∈ Finset.range (max p.natDegree q.natDegree + 1), w (p.coeff i * θ ^ i) ≤ 1 :=
    fun i _ => TameExtensionCompatibility.ResidueReduction.le_mul (hc i).1 (TameExtensionCompatibility.ResidueReduction.le_pow hθ i)
  refine ⟨TameExtensionCompatibility.ResidueReduction.le_sum _ _ hterm, ?_⟩
  change TameExtensionCompatibility.ResidueReduction.residueMap w _ = _
  rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TameExtensionCompatibility.ResidueReduction.residue_mul (hc i).1 (TameExtensionCompatibility.ResidueReduction.le_pow hθ i), TameExtensionCompatibility.ResidueReduction.residue_pow hθ]
  congr 1
  exact (hc i).2

lemma residue_derivative_lift (p : Polynomial Ω) (q : Polynomial (residueFieldKaehler w)) (hc : ∀ i, w (p.coeff i) ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (p.coeff i) = q.coeff i) :
    ∀ i, w ((derivative p).coeff i) ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w ((derivative p).coeff i) = (derivative q).coeff i := by
  intro i
  rw [coeff_derivative, coeff_derivative]
  have e1 : (↑i + 1 : Ω) = ((i + 1 : ℕ) : Ω) := by push_cast; rfl
  have e2 : (↑i + 1 : residueFieldKaehler w) = ((i + 1 : ℕ) : residueFieldKaehler w) := by push_cast; rfl
  rw [e1, e2]
  refine ⟨TameExtensionCompatibility.ResidueReduction.le_mul (hc _).1 (TameExtensionCompatibility.ResidueReduction.le_natCast _), ?_⟩
  change TameExtensionCompatibility.ResidueReduction.residueMap w _ = _
  rw [TameExtensionCompatibility.ResidueReduction.residue_mul (hc _).1 (TameExtensionCompatibility.ResidueReduction.le_natCast _), TameExtensionCompatibility.ResidueReduction.residue_natCast]
  congr 1
  exact (hc _).2

lemma valuation_sub_lt_of_residue_eq {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w a = Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w b) : w (a - b) < 1 := by
  refine (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (w.map_sub_le ha hb)).1 ?_
  rw [TameExtensionCompatibility.ResidueReduction.residue_sub ha hb]
  exact sub_eq_zero.2 h

variable {n : ℕ} (K : IntermediateField (liftingBase w C) (residueFieldKaehler w)) (Wb : Fin n → K)

lemma derivative_residue_ne_zero (h : Polynomial (adjoin (liftingBase w C) (Set.range Wb))) :
    ∃ (G : Polynomial (MvPolynomial (Fin n) (liftingBase w C))) (D : MvPolynomial (Fin n) (liftingBase w C)),
      MvPolynomial.aeval Wb D ≠ 0 ∧ G.map (MvPolynomial.aeval Wb).toRingHom =
        Polynomial.C (MvPolynomial.aeval Wb D) * h.map (algebraMap (adjoin (liftingBase w C) (Set.range Wb)) K) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨G1, D1, h1, e1⟩ := hp
    obtain ⟨G2, D2, h2, e2⟩ := hq
    refine ⟨Polynomial.C D2 * G1 + Polynomial.C D1 * G2, D1 * D2, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, e1, e2,
      map_mul, Polynomial.C_mul, Polynomial.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial i e =>
    obtain ⟨a, ⟨qa, rfl⟩, b, ⟨qb, rfl⟩, he⟩ := by
      have := e.2
      rw [mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at this
      exact this
    by_cases hb : MvPolynomial.aeval Wb qb = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : e = 0 := Subtype.ext (by rw [he]; simp [hb])
      simp [this]
    · refine ⟨monomial i qa, qb, hb, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.map_monomial, C_mul_monomial]
      congr 1
      change MvPolynomial.aeval Wb qa = MvPolynomial.aeval Wb qb * (e : K)
      rw [he]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      field_simp

lemma eval_congr_residue (α : K) (G : Polynomial (MvPolynomial (Fin n) (liftingBase w C))) :
    (((G.map (MvPolynomial.aeval Wb).toRingHom).eval α : K) : residueFieldKaehler w) =
      (G.map (MvPolynomial.aeval (fun l => (Wb l : residueFieldKaehler w))).toRingHom).eval (α : residueFieldKaehler w) := by
  have hom : K.val.toRingHom.comp (MvPolynomial.aeval Wb).toRingHom =
      (MvPolynomial.aeval (fun l => (Wb l : residueFieldKaehler w))).toRingHom := RingHom.ext fun q => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe Wb q
  rw [eval_map, eval_map]
  exact (Polynomial.hom_eval₂ G _ K.val.toRingHom α).trans (by rw [hom]; rfl)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
