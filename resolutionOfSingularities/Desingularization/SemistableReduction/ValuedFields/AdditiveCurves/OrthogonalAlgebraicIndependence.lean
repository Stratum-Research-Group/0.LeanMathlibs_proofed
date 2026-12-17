import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InitialWeight
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime]

section
variable {b : ℕ}

def modP (e : Fin b →₀ ℕ) : Fin b → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def divByP (p : ℕ) (e : Fin b →₀ ℕ) : Fin b →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) e

noncomputable def eval (I : Fin b → Fin p) : Fin b →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (I i : ℕ)

variable [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [CharP k p]

noncomputable def root (p : ℕ) [Fact p.Prime] [CharP k p] (c : k) : k :=
  Classical.choose (Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.exists_pow_char k p 1 c)

lemma root_pow_eq (c : k) : root p c ^ p = c :=
  by simpa [root] using Classical.choose_spec (Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.exists_pow_char k p 1 c)

open Classical in
noncomputable def quotientByDegree (P : MvPolynomial (Fin b) k) (I : Fin b → Fin p) : MvPolynomial (Fin b) k :=
  ∑ e ∈ P.support.filter (fun e => modP (p := p) e = I), MvPolynomial.monomial (divByP p e) (root p (coeff e P))

lemma exponent_eq (e : Fin b →₀ ℕ) : p • divByP p e + eval (modP (p := p) e) = e := by
  ext i
  simp [divByP, eval, modP, Nat.div_add_mod]

lemma eq_sum_monomials (P : MvPolynomial (Fin b) k) :
    P = ∑ I : Fin b → Fin p, MvPolynomial.monomial (eval I) (1 : k) * quotientByDegree P I ^ p := by
  classical
  have h1 : ∀ I : Fin b → Fin p, MvPolynomial.monomial (eval I) (1 : k) * quotientByDegree P I ^ p =
      ∑ e ∈ P.support.filter (fun e => modP (p := p) e = I), MvPolynomial.monomial e (coeff e P) := by
    intro I
    rw [quotientByDegree, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [monomial_pow, root_pow_eq, monomial_mul, one_mul]
    congr 1
    rw [(Finset.mem_filter.1 he).2.symm, add_comm, exponent_eq]
  simp_rw [h1]
  rw [Finset.sum_fiberwise P.support (fun e => modP (p := p) e) (fun e => MvPolynomial.monomial e (coeff e P))]
  exact (support_sum_monomial_coeff P).symm

lemma natDegree_definingPolynomial (P : MvPolynomial (Fin b) k) (I : Fin b → Fin p) :
    p * (quotientByDegree P I).totalDegree ≤ P.totalDegree := by
  classical
  rw [quotientByDegree]
  have h := totalDegree_finsetSum (P.support.filter (fun e => modP (p := p) e = I))
    (fun e => MvPolynomial.monomial (divByP p e) (root p (coeff e P)))
  refine (Nat.mul_le_mul_left p h).trans ?_
  rw [Finset.mul_sup₀]
  refine Finset.sup_le fun e he => ?_
  refine (Nat.mul_le_mul_left p (totalDegree_monomial_le _ _)).trans ?_
  refine le_trans ?_ (le_totalDegree (Finset.mem_filter.1 he).1)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by simp [divByP, Nat.mul_div_le]

end

section
variable {L : Type u} [Field L] [Algebra k L] {b : ℕ}

lemma aeval_eq_eval (W : Fin b → L) (I : Fin b → Fin p) :
    aeval W (MvPolynomial.monomial (eval I) (1 : k)) = monomial W I := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp [eval, monomial]

lemma valuation_aeval_le_max_coeff (v : Valuation L ℝ≥0) {W : Fin b → L} (hW : ∀ i, v (W i) ≤ 1)
    (P : MvPolynomial (Fin b) k) (hle : ∀ d, v (algebraMap k L (P.coeff d)) ≤ 1) :
    v (aeval W P) ≤ 1 := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine Valuation.map_sum_le v fun d _ => ?_
  rw [aeval_monomial, map_mul]
  refine mul_le_one' (hle d) ?_
  rw [Finsupp.prod, map_prod]
  exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hW i) _

lemma coeff_definingPolynomial [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [CharP k p] (P : MvPolynomial (Fin b) k) (e : Fin b →₀ ℕ) :
    (quotientByDegree (p := p) P (modP (p := p) e)).coeff (divByP p e) = root p (P.coeff e) := by
  classical
  rw [quotientByDegree, coeff_sum, Finset.sum_eq_single e]
  · rw [coeff_monomial, if_pos rfl]
  · intro e' he' hne
    rw [coeff_monomial, if_neg]
    intro h'
    apply hne
    have := exponent_eq (p := p) e'
    rw [h', (Finset.mem_filter.1 he').2, exponent_eq] at this
    exact this.symm
  · intro he
    rw [coeff_monomial, if_pos rfl]
    have h0 : P.coeff e = 0 := by
      by_contra hc
      exact he (Finset.mem_filter.2 ⟨mem_support_iff.2 hc, rfl⟩)
    rw [h0]
    exact (pow_eq_zero_iff hp.out.ne_zero).1 (root_pow_eq (p := p) (0 : k))

theorem valuation_aeval_eq_one [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [CharP k p] (v : Valuation L ℝ≥0)
    {W : Fin b → L} (hW : ∀ i, v (W i) = 1)
    (hO : ∀ a : (Fin b → Fin p) → L, ∀ J, v (a J) ^ p ≤ v (∑ I, monomial W I * a I ^ p)) :
    ∀ D, ∀ P : MvPolynomial (Fin b) k, P.totalDegree = D →
      (∀ d, v (algebraMap k L (P.coeff d)) ≤ 1) → (∃ d, v (algebraMap k L (P.coeff d)) = 1) →
      v (aeval W P) = 1 := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro P h hle hex
  obtain ⟨d0, hd0⟩ := hex
  refine le_antisymm (valuation_aeval_le_max_coeff v (fun i => (hW i).le) P hle) ?_
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    rw [totalDegree_eq_zero_iff_eq_C] at h
    rw [h] at hd0 ⊢
    rw [aeval_C]
    rw [coeff_C] at hd0
    split_ifs at hd0 with hz
    · exact hd0.ge
    · simp at hd0
  · classical
    set J := modP (p := p) d0
    have hQle : ∀ m, v (algebraMap k L ((quotientByDegree (p := p) P J).coeff m)) ≤ 1 := by
      intro m
      rw [quotientByDegree, coeff_sum, map_sum]
      refine Valuation.map_sum_le v fun e _ => ?_
      rw [coeff_monomial]
      split_ifs
      · have h1 : v (algebraMap k L (root p (P.coeff e))) ^ p ≤ 1 := by
          rw [← map_pow, ← map_pow, root_pow_eq]; exact hle e
        exact (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 h1
      · simp
    have hQ1 : v (algebraMap k L ((quotientByDegree (p := p) P J).coeff (divByP p d0))) = 1 := by
      rw [coeff_definingPolynomial]
      have h1 : v (algebraMap k L (root p (P.coeff d0))) ^ p = 1 := by
        rw [← map_pow, ← map_pow, root_pow_eq]; exact hd0
      exact (pow_eq_one_iff_of_nonneg zero_le hp.out.ne_zero).1 h1
    have hdeg := natDegree_definingPolynomial (p := p) P J
    have hlt : (quotientByDegree (p := p) P J).totalDegree < D := by
      have := hp.out.two_le
      subst h
      nlinarith
    have h1 := ih _ hlt _ rfl hQle ⟨_, hQ1⟩
    have hsum : aeval W P = ∑ I, monomial W I * aeval W (quotientByDegree (p := p) P I) ^ p := by
      conv_lhs => rw [eq_sum_monomials (p := p) P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_pow, aeval_eq_eval]
    have := hO (fun I => aeval W (quotientByDegree (p := p) P I)) J
    rw [← hsum, h1, one_pow] at this
    exact this

lemma valuation_monomial (v : Valuation L ℝ≥0) {W : Fin b → L} (hW : ∀ i, v (W i) = 1) (I : Fin b → Fin p) :
    v (monomial W I) = 1 := by
  simp [monomial, map_prod, hW]

lemma mem_valuationSubring_of_isOrthogonal [CharP L p] (v : Valuation L ℝ≥0) {W : Fin b → L} (hW : ∀ i, v (W i) = 1)
    (hO : ImmediateOrthogonality.Orthogonal v (ImmediateOrthogonality.powerMap p ⊤) (fun I : Fin b → Fin p => monomial W I)) :
    ∀ a : (Fin b → Fin p) → L, ∀ J, v (a J) ^ p ≤ v (∑ I, monomial W I * a I ^ p) := by
  intro a J
  have := hO.2 (fun I => a I ^ p) (fun I => ImmediateOrthogonality.pow_mem_powers (S := ⊤) trivial) J
  rw [show ∑ I, monomial W I * a I ^ p = ∑ I, a I ^ p * monomial W I from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  rw [map_mul, map_pow, valuation_monomial v hW, mul_one] at this
  exact this

theorem algebraicIndependent_residue_of_isOrthogonal [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [CharP k p] [CharP L p] (v : Valuation L ℝ≥0)
    {W : Fin b → L} (hW : ∀ i, v (W i) = 1)
    (hO : ImmediateOrthogonality.Orthogonal v (ImmediateOrthogonality.powerMap p ⊤) (fun I : Fin b → Fin p => monomial W I)) :
    IsResidueAlgIndependent k v W := by
  intro P hle hex
  exact valuation_aeval_eq_one (p := p) v hW (mem_valuationSubring_of_isOrthogonal v hW hO) _ P rfl hle hex

theorem algebraicIndependent_of_isOrthogonal [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [CharP k p] [CharP L p] {W : Fin b → L} (hW : ∀ i, W i ≠ 0)
    (hO : ImmediateOrthogonality.Orthogonal (ImmediateOrthogonality.initialWeight L) (ImmediateOrthogonality.powerMap p ⊤) (fun I : Fin b → Fin p => monomial W I)) :
    AlgebraicIndependent k W := by
  have hW1 : ∀ i, ImmediateOrthogonality.initialWeight L (W i) = 1 := fun i => ImmediateOrthogonality.weight_of_ne (hW i)
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have hle : ∀ d, ImmediateOrthogonality.initialWeight L (algebraMap k L (P.coeff d)) ≤ 1 := fun d => by
    by_cases hd : P.coeff d = 0
    · simp [hd]
    · exact (ImmediateOrthogonality.weight_of_ne ((map_ne_zero _).2 hd)).le
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
  have := algebraicIndependent_residue_of_isOrthogonal (p := p) (ImmediateOrthogonality.initialWeight L) hW1 hO P hle
    ⟨d, ImmediateOrthogonality.weight_of_ne ((map_ne_zero _).2 hd)⟩
  rw [hP, map_zero] at this
  exact zero_ne_one this

end
