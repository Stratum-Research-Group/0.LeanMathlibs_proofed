import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ApproxSpanningTrivialValuation

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime]

section
variable {b : ℕ}

def modExponent (e : Fin b →₀ ℕ) : Fin b → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def divExponent (p : ℕ) (e : Fin b →₀ ℕ) : Fin b →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) e

noncomputable def exponentVector (I : Fin b → Fin p) : Fin b →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (I i : ℕ)

variable [Desingularization.PerfectBaseField k] [CharP k p]

noncomputable def pthRoot (p : ℕ) [Fact p.Prime] [CharP k p] (c : k) : k :=
  Classical.choose (Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p 1 c)

lemma root_pow (c : k) : pthRoot p c ^ p = c :=
  by simpa [pthRoot] using Classical.choose_spec (Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p 1 c)

open Classical in
noncomputable def pthRootPart (P : MvPolynomial (Fin b) k) (I : Fin b → Fin p) : MvPolynomial (Fin b) k :=
  ∑ e ∈ P.support.filter (fun e => modExponent (p := p) e = I), monomial (divExponent p e) (pthRoot p (coeff e P))

lemma smul_divExponent_add_exponentVector_modExponent (e : Fin b →₀ ℕ) : p • divExponent p e + exponentVector (modExponent (p := p) e) = e := by
  ext i
  simp [divExponent, exponentVector, modExponent, Nat.div_add_mod]

lemma eq_sum_monomial_mul_pow (P : MvPolynomial (Fin b) k) :
    P = ∑ I : Fin b → Fin p, monomial (exponentVector I) (1 : k) * pthRootPart P I ^ p := by
  classical
  have h1 : ∀ I : Fin b → Fin p, monomial (exponentVector I) (1 : k) * pthRootPart P I ^ p =
      ∑ e ∈ P.support.filter (fun e => modExponent (p := p) e = I), monomial e (coeff e P) := by
    intro I
    rw [pthRootPart, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [monomial_pow, root_pow, monomial_mul, one_mul]
    congr 1
    rw [(Finset.mem_filter.1 he).2.symm, add_comm, smul_divExponent_add_exponentVector_modExponent]
  simp_rw [h1]
  rw [Finset.sum_fiberwise P.support (fun e => modExponent (p := p) e) (fun e => monomial e (coeff e P))]
  exact (support_sum_monomial_coeff P).symm

lemma mul_totalDegree_le_totalDegree (P : MvPolynomial (Fin b) k) (I : Fin b → Fin p) :
    p * (pthRootPart P I).totalDegree ≤ P.totalDegree := by
  classical
  rw [pthRootPart]
  have h := totalDegree_finsetSum (P.support.filter (fun e => modExponent (p := p) e = I))
    (fun e => monomial (divExponent p e) (pthRoot p (coeff e P)))
  refine (Nat.mul_le_mul_left p h).trans ?_
  rw [Finset.mul_sup₀]
  refine Finset.sup_le fun e he => ?_
  refine (Nat.mul_le_mul_left p (totalDegree_monomial_le _ _)).trans ?_
  refine le_trans ?_ (le_totalDegree (Finset.mem_filter.1 he).1)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by simp [divExponent, Nat.mul_div_le]

end

section
variable {L : Type u} [Field L] [Algebra k L] {b : ℕ}

lemma aeval_monomial_ev (W : Fin b → L) (I : Fin b → Fin p) :
    aeval W (monomial (exponentVector I) (1 : k)) = basisMonomial W I := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp [exponentVector, basisMonomial]

lemma valuation_aeval_le_one (v : Valuation L ℝ≥0) (hk : ∀ c : k, v (algebraMap k L c) ≤ 1)
    {W : Fin b → L} (hW : ∀ i, v (W i) ≤ 1) (P : MvPolynomial (Fin b) k) : v (aeval W P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add P Q hP hQ => rw [map_add]; exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P i hP => rw [map_mul, aeval_X, map_mul]; exact mul_le_one' hP (hW i)

theorem valuation_aeval_eq_one [Desingularization.PerfectBaseField k] [CharP k p] (v : Valuation L ℝ≥0)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {W : Fin b → L} (hW : ∀ i, v (W i) = 1)
    (hO : ∀ a : (Fin b → Fin p) → L, ∀ J, v (a J) ^ p ≤ v (∑ I, basisMonomial W I * a I ^ p)) :
    ∀ D, ∀ P : MvPolynomial (Fin b) k, P.totalDegree = D → P ≠ 0 → v (aeval W P) = 1 := by
  have hk' : ∀ c : k, v (algebraMap k L c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hk c hc).le
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro P h hP
  refine le_antisymm (valuation_aeval_le_one v hk' (fun i => (hW i).le) P) ?_
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    rw [totalDegree_eq_zero_iff_eq_C] at h
    rw [h, aeval_C]
    refine (hk _ fun hc => hP ?_).ge
    rw [h, hc, map_zero]
  · obtain ⟨J, hJ⟩ : ∃ J, pthRootPart (p := p) P J ≠ 0 := by
      by_contra hne
      push Not at hne
      apply hP
      rw [eq_sum_monomial_mul_pow (p := p) P]
      simp [hne, zero_pow hp.out.ne_zero]
    have hdeg := mul_totalDegree_le_totalDegree (p := p) P J
    have hlt : (pthRootPart (p := p) P J).totalDegree < D := by
      have := hp.out.two_le
      subst h
      nlinarith
    have h1 := ih _ hlt _ rfl hJ
    have hsum : aeval W P = ∑ I, basisMonomial W I * aeval W (pthRootPart (p := p) P I) ^ p := by
      conv_lhs => rw [eq_sum_monomial_mul_pow (p := p) P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_pow, aeval_monomial_ev]
    have := hO (fun I => aeval W (pthRootPart (p := p) P I)) J
    rw [← hsum, h1, one_pow] at this
    exact this

lemma valuation_mon_eq_one (v : Valuation L ℝ≥0) {W : Fin b → L} (hW : ∀ i, v (W i) = 1) (I : Fin b → Fin p) :
    v (basisMonomial W I) = 1 := by
  simp [basisMonomial, map_prod, hW]

lemma valuation_pow_le_of_orthogonal [CharP L p] (v : Valuation L ℝ≥0) {W : Fin b → L} (hW : ∀ i, v (W i) = 1)
    (hO : ImmediateExtensions.IsOrthogonal v (ImmediateExtensions.frobeniusImage p ⊤) (fun I : Fin b → Fin p => basisMonomial W I)) :
    ∀ a : (Fin b → Fin p) → L, ∀ J, v (a J) ^ p ≤ v (∑ I, basisMonomial W I * a I ^ p) := by
  intro a J
  have := hO.2 (fun I => a I ^ p) (fun I => ImmediateExtensions.pow_mem_frobeniusImage (S := ⊤) trivial) J
  rw [show ∑ I, basisMonomial W I * a I ^ p = ∑ I, a I ^ p * basisMonomial W I from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  rw [map_mul, map_pow, valuation_mon_eq_one v hW, mul_one] at this
  exact this

theorem residuallyIndependent_of_orthogonal [Desingularization.PerfectBaseField k] [CharP k p] [CharP L p] (v : Valuation L ℝ≥0)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {W : Fin b → L} (hW : ∀ i, v (W i) = 1)
    (hO : ImmediateExtensions.IsOrthogonal v (ImmediateExtensions.frobeniusImage p ⊤) (fun I : Fin b → Fin p => basisMonomial W I)) :
    Desingularization.AlgebraicIndependentResidues k v W := fun P hP =>
  valuation_aeval_eq_one (p := p) v hk hW (valuation_pow_le_of_orthogonal v hW hO) _ P rfl hP

theorem algebraicIndependent_of_orthogonal_monomials [Desingularization.PerfectBaseField k] [CharP k p] [CharP L p] {W : Fin b → L} (hW : ∀ i, W i ≠ 0)
    (hO : ImmediateExtensions.IsOrthogonal (ImmediateExtensions.trivialValuation L) (ImmediateExtensions.frobeniusImage p ⊤) (fun I : Fin b → Fin p => basisMonomial W I)) :
    AlgebraicIndependent k W := by
  have hW1 : ∀ i, ImmediateExtensions.trivialValuation L (W i) = 1 := fun i => ImmediateExtensions.trivialValuation_eq_one_of_ne_zero (hW i)
  have hk : ∀ c : k, c ≠ 0 → ImmediateExtensions.trivialValuation L (algebraMap k L c) = 1 := fun c hc =>
    ImmediateExtensions.trivialValuation_eq_one_of_ne_zero ((map_ne_zero _).2 hc)
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have := residuallyIndependent_of_orthogonal (p := p) (ImmediateExtensions.trivialValuation L) hk hW1 hO P hne
  rw [hP, map_zero] at this
  exact zero_ne_one this

end
