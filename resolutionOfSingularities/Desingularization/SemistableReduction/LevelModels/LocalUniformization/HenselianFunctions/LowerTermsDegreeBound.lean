import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExactPairWordEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

section
variable {R : Type*} [CommRing R] {e M : ℕ}

def LowerTermsDegreeBound (q : ℕ) (P : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) : Prop :=
  ∀ d ∈ P.support, d.degree < q ∧ (P.coeff d).totalDegree + d.degree ≤ q

theorem lowerTermsDegreeBound_zero (q : ℕ) : LowerTermsDegreeBound q (0 : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) := by
  intro d hd; simp at hd

theorem good_add {q : ℕ} {P Q : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)} (h1 : LowerTermsDegreeBound q P) (h2 : LowerTermsDegreeBound q Q) :
    LowerTermsDegreeBound q (P + Q) := by
  intro d hd
  have hd' := MvPolynomial.support_add hd
  have hdeg : d.degree < q := by
    rcases Finset.mem_union.1 hd' with h | h
    · exact (h1 d h).1
    · exact (h2 d h).1
  have b1 : (P.coeff d).totalDegree + d.degree ≤ q := by
    by_cases h : d ∈ P.support
    · exact (h1 d h).2
    · rw [MvPolynomial.notMem_support_iff.1 h, totalDegree_zero]; omega
  have b2 : (Q.coeff d).totalDegree + d.degree ≤ q := by
    by_cases h : d ∈ Q.support
    · exact (h2 d h).2
    · rw [MvPolynomial.notMem_support_iff.1 h, totalDegree_zero]; omega
  refine ⟨hdeg, ?_⟩
  rw [MvPolynomial.coeff_add_apply]
  have := totalDegree_add (P.coeff d) (Q.coeff d)
  have : max (P.coeff d).totalDegree (Q.coeff d).totalDegree + d.degree ≤ q := by
    rcases le_total (P.coeff d).totalDegree (Q.coeff d).totalDegree with h | h
    · rw [max_eq_right h]; exact b2
    · rw [max_eq_left h]; exact b1
  omega

theorem lowerTermsDegreeBound_sum {ι : Type*} {q : ℕ} (s : Finset ι) (f : ι → MvPolynomial (Fin e) (MvPolynomial (Fin M) R))
    (h : ∀ i ∈ s, LowerTermsDegreeBound q (f i)) : LowerTermsDegreeBound q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerTermsDegreeBound_zero q
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact good_add (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem good_C {q : ℕ} (hq : 0 < q) (c : MvPolynomial (Fin M) R) (hc : c.totalDegree ≤ q) :
    LowerTermsDegreeBound q (C c : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) := by
  intro d hd
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h; simp [hq, hc]
  · exact absurd rfl hd

theorem lowerTermsDegreeBound_C_mul_X_pow {q : ℕ} (c : MvPolynomial (Fin M) R) (j : Fin e) (m : ℕ) (hm : m < q)
    (hc : c.totalDegree + m ≤ q) : LowerTermsDegreeBound q (C c * X j ^ m : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) := by
  intro d hd
  rw [C_mul_X_pow_eq_monomial, mem_support_iff, coeff_monomial] at hd
  split_ifs at hd with h
  · subst h
    rw [C_mul_X_pow_eq_monomial, coeff_monomial, if_pos rfl, Finsupp.degree_single]
    exact ⟨hm, hc⟩
  · exact absurd rfl hd

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

theorem good_thetaLowerTerms (hp : 2 ≤ p) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) :
    LowerTermsDegreeBound (p ^ TH.D) (psiLowerTerms TH t l) := by
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  refine lowerTermsDegreeBound_sum _ _ fun j _ => lowerTermsDegreeBound_sum _ _ fun i hi => good_add ?_ ?_
  · refine good_C hq _ ?_
    have hi' : i ≤ TH.D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X, mul_one]
    exact Nat.pow_le_pow_right (by omega) hi'
  · have hi' : i ≤ TH.D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    split_ifs with h
    · exact lowerTermsDegreeBound_zero _
    · rcases lt_or_eq_of_le hi' with hlt | heq
      · refine lowerTermsDegreeBound_C_mul_X_pow _ _ _ (Nat.pow_lt_pow_right (by omega) hlt) ?_
        rw [totalDegree_C, zero_add]
        exact (Nat.pow_lt_pow_right (by omega) hlt).le
      · subst heq
        have hjl : j ≠ l := fun hj => h ⟨hj, rfl⟩
        have h0 : psiCoeffInteger TH t l (Sum.inr j) TH.D = 0 := by
          apply Subtype.ext; apply Subtype.ext
          change (TH.ψ t l (Sum.inr j)).coeff TH.D = 0
          rw [(TH.ψ_lead t).1 l j, if_neg (Ne.symm hjl)]
        rw [h0, map_zero, map_zero, zero_mul]
        exact lowerTermsDegreeBound_zero _

theorem nearLowerTerms_degree_bound (hp : 2 ≤ p) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) :
    ∀ r l, ∀ d ∈ (nearLowerTerms (nA := nA) TH r l).support, d.degree < p ^ TH.D ∧
      ((nearLowerTerms (nA := nA) TH r l).coeff d).totalDegree + d.degree ≤ p ^ TH.D := by
  intro r l
  refine Fin.addCases (fun r' => ?_) (fun t => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · refine Fin.addCases (fun r₃ => ?_) (fun t => ?_) r''
      · simp only [nearLowerTerms, Fin.append_left]; exact lowerTermsDegreeBound_zero _
      · simp only [nearLowerTerms, Fin.append_left, Fin.append_right]; exact good_thetaLowerTerms hp TH t l
    · simp only [nearLowerTerms, Fin.append_left, Fin.append_right]; exact good_thetaLowerTerms hp TH t l
  · simp only [nearLowerTerms, Fin.append_right]; exact lowerTermsDegreeBound_zero _

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
