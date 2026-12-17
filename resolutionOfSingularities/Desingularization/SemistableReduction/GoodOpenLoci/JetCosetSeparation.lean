import Desingularization.SemistableReduction.GoodOpenLoci.FiniteIndexEvalValuation
import Desingularization.SemistableReduction.GoodOpenLoci.IntegralCoeffsValuationEval
import Desingularization.SemistableReduction.GoodOpenLoci.ResidueIdeal

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem exists_jet_coset_separating_points [Finite k] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P₀ : Fin 2 → Ω)
    (hP₀ : ∀ i, w (P₀ i) ≤ 1)
    (halg : ∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (P₀ i) f) < 1)
    (T : Finset (Fin 2 → Ω))
    (hT : ∀ Q ∈ T, (∀ i, w (Q i) ≤ 1) ∧
      (∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (Q i) f) < 1) ∧
      ¬ (∀ g : MvPolynomial (Fin 2) k, w (aeval P₀ g) < 1 → w (aeval Q g) < 1)) :
    ∃ (h₀ : MvPolynomial (Fin 2) k) (I : Ideal (MvPolynomial (Fin 2) k)),
      (∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ Polynomial.aeval (X i : MvPolynomial (Fin 2) k) f ∈ I) ∧
      (∀ g ∈ I, w (aeval P₀ g) < 1) ∧
      ∀ h, h - h₀ ∈ I →
        (w (aeval P₀ (pderiv 0 h) - 1) < 1 ∧ w (aeval P₀ (pderiv 1 h)) < 1) ∧
        (∀ Q ∈ T, 1 ≤ w (aeval Q h - aeval P₀ h)) ∧
        (∀ Q : Fin 2 → Ω, (∀ i, w (Q i) ≤ 1) → (1 ≤ w (Q 0 - P₀ 0) ∨ 1 ≤ w (Q 1 - P₀ 1)) →
          (∀ g : MvPolynomial (Fin 2) k, w (aeval P₀ g) < 1 → w (aeval Q g) < 1) →
          1 ≤ w (aeval Q h - aeval P₀ h)) := by
  classical
  set m₀ := residueIdeal w hw P₀ hP₀ with hm₀def
  have hm₀ : ∀ g, g ∈ m₀ ↔ w (aeval P₀ g) < 1 := fun g => Iff.rfl
  have hmax : m₀.IsMaximal := residueIdeal_isMaximal w hw P₀ hP₀ halg
  have hfin : Finite (MvPolynomial (Fin 2) k ⧸ m₀) := finite_quotient_residueIdeal w hw P₀ hP₀ halg
  let _ : Field (MvPolynomial (Fin 2) k ⧸ m₀) := Ideal.Quotient.field m₀
  have hmkA : ∀ (x : MvPolynomial (Fin 2) k) (p : Polynomial k),
      Ideal.Quotient.mk m₀ (Polynomial.aeval x p) = Polynomial.aeval (Ideal.Quotient.mk m₀ x) p := by
    intro x p
    have e := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k m₀) x p
    rw [Ideal.Quotient.mkₐ_eq_mk] at e
    exact e.symm
  have hevA : ∀ (P : Fin 2 → Ω) (x : MvPolynomial (Fin 2) k) (p : Polynomial k),
      aeval P (Polynomial.aeval x p) = Polynomial.aeval (aeval P x) p := fun P x p =>
    (Polynomial.aeval_algHom_apply (MvPolynomial.aeval P) x p).symm
  obtain ⟨γ, hγ0, hγ⟩ := exists_ne_zero_forall_exists_aeval_eq (k := k) (K := MvPolynomial (Fin 2) k ⧸ m₀)
  obtain ⟨g₀, hg₀⟩ := Ideal.Quotient.mk_surjective γ
  obtain ⟨a, ha⟩ := hγ (Ideal.Quotient.mk m₀ (X 0))
  obtain ⟨b, hb⟩ := hγ (Ideal.Quotient.mk m₀ (X 1))
  have hint : ∀ i, IsIntegral k (Ideal.Quotient.mk m₀ (X i)) := fun i => by
    obtain ⟨f, hf, hfw⟩ := halg i
    exact isIntegral_mk_X_residueIdeal w hw P₀ hP₀ i f hf hfw
  set π : Fin 2 → Polynomial k := fun i => minpoly k (Ideal.Quotient.mk m₀ (X i)) with hπdef
  have hπ0 : ∀ i, Ideal.Quotient.mk m₀ (Polynomial.aeval (X i) (π i)) = 0 := fun i => by
    rw [hmkA]; exact minpoly.aeval k _
  have hπm : ∀ i, Polynomial.aeval (X i : MvPolynomial (Fin 2) k) (π i) ∈ m₀ := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.1 (hπ0 i)
  have hv : ∀ i, ∃ v : Polynomial k, Ideal.Quotient.mk m₀ (Polynomial.aeval (X i) v) *
      Ideal.Quotient.mk m₀ (Polynomial.aeval (X i) (Polynomial.derivative (π i))) = 1 := by
    intro i
    obtain ⟨u, v, huv⟩ : IsCoprime (π i) (Polynomial.derivative (π i)) :=
      PerfectField.separable_of_irreducible (minpoly.irreducible (hint i))
    refine ⟨v, ?_⟩
    have e := congrArg (Polynomial.aeval (Ideal.Quotient.mk m₀ (X i))) huv
    have hπa : Polynomial.aeval (Ideal.Quotient.mk m₀ (X i)) (π i) = 0 := minpoly.aeval k _
    rw [map_add, map_mul, map_mul, map_one, hπa] at e
    rw [hmkA, hmkA]
    linear_combination e
  obtain ⟨v₀, hv₀⟩ := hv 0
  obtain ⟨v₁, hv₁⟩ := hv 1
  set F₀ : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) (π 0) with hF₀
  set F₁ : MvPolynomial (Fin 2) k := Polynomial.aeval (X 1) (π 1) with hF₁
  set s₀ : MvPolynomial (Fin 2) k := (1 - pderiv 0 g₀) * Polynomial.aeval (X 0) v₀ with hs₀
  set s₁ : MvPolynomial (Fin 2) k := -(pderiv 1 g₀) * Polynomial.aeval (X 1) v₁ with hs₁
  set g₁ := g₀ + s₀ * F₀ + s₁ * F₁ with hg₁def
  have hd00 : pderiv 0 F₀ = Polynomial.aeval (X 0) (Polynomial.derivative (π 0)) := by
    rw [hF₀, Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one]
  have hd01 : pderiv 0 F₁ = 0 := by
    rw [hF₁, Derivation.map_aeval, pderiv_X_of_ne (by decide), smul_zero]
  have hd10 : pderiv 1 F₀ = 0 := by
    rw [hF₀, Derivation.map_aeval, pderiv_X_of_ne (by decide), smul_zero]
  have hd11 : pderiv 1 F₁ = Polynomial.aeval (X 1) (Polynomial.derivative (π 1)) := by
    rw [hF₁, Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one]
  have hF0 : Ideal.Quotient.mk m₀ F₀ = 0 := hπ0 0
  have hF1 : Ideal.Quotient.mk m₀ F₁ = 0 := hπ0 1
  have hg₁ : Ideal.Quotient.mk m₀ g₁ = γ := by
    simp only [hg₁def, map_add, map_mul, hF0, hF1, hg₀, mul_zero, add_zero]
  have hD0 : Ideal.Quotient.mk m₀ (pderiv 0 g₁) = 1 := by
    simp only [hg₁def, map_add, Derivation.leibniz, hd00, hd01, smul_eq_mul, map_mul, map_sub,
      map_one, map_neg, map_zero, hF0, hF1, hs₀, hs₁]
    linear_combination (1 - Ideal.Quotient.mk m₀ (pderiv 0 g₀)) * hv₀
  have hD1 : Ideal.Quotient.mk m₀ (pderiv 1 g₁) = 0 := by
    simp only [hg₁def, map_add, Derivation.leibniz, hd10, hd11, smul_eq_mul, map_mul, map_sub,
      map_one, map_neg, map_zero, hF0, hF1, hs₀, hs₁]
    linear_combination (-Ideal.Quotient.mk m₀ (pderiv 1 g₀)) * hv₁
  have hTe : ∀ Q ∈ T, ∃ e : MvPolynomial (Fin 2) k, w (aeval Q e) < 1 ∧ ¬ w (aeval P₀ e) < 1 := by
    intro Q hQ
    obtain ⟨hQi, hQalg, hQn⟩ := hT Q hQ
    have hmaxQ := residueIdeal_isMaximal w hw Q hQi hQalg
    by_contra hc
    push Not at hc
    apply hQn
    have hle : residueIdeal w hw Q hQi ≤ m₀ := fun e he => (hm₀ e).2 (hc e he)
    have heq : residueIdeal w hw Q hQi = m₀ := hmaxQ.eq_of_le hmax.ne_top hle
    intro g hg
    have : g ∈ residueIdeal w hw Q hQi := by rw [heq]; exact (hm₀ g).2 hg
    exact this
  choose! E hEQ hEP using hTe
  set e' := ∏ Q ∈ T, E Q with he'def
  have he'0 : Ideal.Quotient.mk m₀ e' ≠ 0 := by
    rw [he'def, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun Q hQ h => hEP Q hQ ((hm₀ _).1 ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have hprodQ : ∀ (F : (Fin 2 → Ω) → MvPolynomial (Fin 2) k) (Q) (hQ : Q ∈ T),
      w (aeval Q (F Q)) < 1 → w (aeval Q (∏ x ∈ T, F x)) < 1 := by
    intro F Q hQ hF
    rw [← Finset.mul_prod_erase T F hQ, map_mul, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) hF
      (valuation_aeval_le_one_of_forall_le_one w hw Q (hT Q hQ).1 _)
  have he'Q : ∀ Q ∈ T, w (aeval Q e') < 1 := fun Q hQ => hprodQ E Q hQ (hEQ Q hQ)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk m₀ e')⁻¹
  set e := e' * c with hedef
  have he1 : 1 - e ∈ m₀ := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [map_sub, map_one, hedef, map_mul, hc, mul_inv_cancel₀ he'0, sub_self]
  set J : Ideal (MvPolynomial (Fin 2) k) := ⨅ Q : T, residueIdeal w hw Q.1 (hT Q.1 Q.2).1 with hJdef
  have hJ : ∀ g, g ∈ J ↔ ∀ Q ∈ T, w (aeval Q g) < 1 := by
    intro g
    rw [hJdef, Submodule.mem_iInf]
    exact ⟨fun h Q hQ => h ⟨Q, hQ⟩, fun h Q => h Q.1 Q.2⟩
  have hpd : ∀ i, ∀ x ∈ m₀ ^ 2, pderiv i x ∈ m₀ := by
    intro i x hx
    rw [sq] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a' ha' b' hb'
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (m₀.mul_mem_right _ ha') (m₀.mul_mem_right _ hb')
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  refine ⟨(1 - (1 - e) ^ 2) * g₁, m₀ ^ 2 ⊓ J, ?_, ?_, ?_⟩
  · have hTa : ∀ Q ∈ T, ∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (Q i) f) < 1 :=
      fun Q hQ => (hT Q hQ).2.1
    choose! FQ hFQ0 hFQw using hTa
    intro i
    refine ⟨π i ^ 2 * ∏ Q ∈ T, FQ Q i, mul_ne_zero (pow_ne_zero _ (minpoly.ne_zero (hint i)))
      (Finset.prod_ne_zero_iff.2 fun Q hQ => hFQ0 Q hQ i), ?_, ?_⟩
    · rw [map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hπm i) 2)
    · refine (hJ _).2 ?_
      intro Q hQ
      rw [map_mul, map_prod, map_mul, map_mul]
      refine mul_lt_one_of_nonneg_of_lt_one_right (valuation_aeval_le_one_of_forall_le_one w hw Q (hT Q hQ).1 _)
        (by positivity) ?_
      refine hprodQ (fun x => Polynomial.aeval (X i) (FQ x i)) Q hQ ?_
      rw [hevA, aeval_X]
      exact hFQw Q hQ i
  · intro g hg
    exact (hm₀ g).1 (Ideal.pow_le_self two_ne_zero hg.1)
  · intro h hh
    have hhm : h - g₁ ∈ m₀ ^ 2 := by
      have e2 : h - g₁ = (h - (1 - (1 - e) ^ 2) * g₁) - (1 - e) ^ 2 * g₁ := by ring
      rw [e2]
      exact sub_mem hh.1 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow he1 2))
    have hmkh : Ideal.Quotient.mk m₀ h = γ := by
      rw [← hg₁]
      exact Ideal.Quotient.eq.2 (Ideal.pow_le_self two_ne_zero hhm)
    have hdh : ∀ i, Ideal.Quotient.mk m₀ (pderiv i h) = Ideal.Quotient.mk m₀ (pderiv i g₁) := by
      intro i
      refine Ideal.Quotient.eq.2 ?_
      rw [← map_sub]
      exact hpd i _ hhm
    have hhP : ¬ w (aeval P₀ h) < 1 := by
      intro hlt
      apply hγ0
      rw [← hmkh]
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hm₀ h).2 hlt)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : pderiv 0 h - 1 ∈ m₀ := by
        refine Ideal.Quotient.eq.1 ?_
        rw [hdh, hD0, map_one]
      have := (hm₀ _).1 this
      rwa [map_sub, map_one] at this
    · refine (hm₀ _).1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
      rw [hdh, hD1]
    · have hhJ : h ∈ J := by
        have e3 : h = (h - (1 - (1 - e) ^ 2) * g₁) + e' * (c * (2 - e) * g₁) := by
          rw [hedef]; ring
        rw [e3]
        refine add_mem hh.2 (J.mul_mem_right _ ?_)
        exact (hJ e').2 he'Q
      intro Q hQ
      exact one_le_valuation_sub_of_lt_one_of_not_lt_one w ((hJ h).1 hhJ Q hQ) hhP
    · intro Q hQi hfar hsub
      by_contra hlt
      push Not at hlt
      have hQh := valuation_aeval_le_one_of_forall_le_one w hw Q hQi h
      have hPh := valuation_aeval_le_one_of_forall_le_one w hw P₀ hP₀ h
      have hcoord : ∀ (j : Fin 2) (p : Polynomial k),
          Polynomial.aeval γ p = Ideal.Quotient.mk m₀ (X j) → w (Q j - P₀ j) < 1 := by
        intro j p hp
        have hmem : X j - Polynomial.aeval h p ∈ m₀ := by
          refine Ideal.Quotient.eq.1 ?_
          rw [hmkA, hmkh, hp]
        have h1 := hsub _ ((hm₀ _).1 hmem)
        have h2 := (hm₀ _).1 hmem
        rw [map_sub, aeval_X, hevA] at h1 h2
        exact valuation_sub_lt_one_of_close_aeval w hw p hQh hPh h1 h2 hlt
      rcases hfar with hf | hf
      · exact absurd (hcoord 0 a ha) (not_lt.2 hf)
      · exact absurd (hcoord 1 b hb) (not_lt.2 hf)

end Desingularization.SemistableReduction.OneParameterFlows.JetSeparation
