import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.HomogeneousIntegrality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.TorusCoactionNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses MvPolynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

def exponentToDegree (m : Fin j →₀ ℕ) : Fin j → ℤ := fun i => (m i : ℤ)

theorem exponentToDegree_add (m m' : Fin j →₀ ℕ) : exponentToDegree (m + m') = exponentToDegree m + exponentToDegree m' := by
  funext i; simp [exponentToDegree]

theorem exponentToDegree_sub {m m' : Fin j →₀ ℕ} (h : m' ≤ m) : exponentToDegree (m - m') = exponentToDegree m - exponentToDegree m' := by
  funext i
  simp only [exponentToDegree, Finsupp.coe_tsub, Pi.sub_apply]
  rw [Nat.cast_sub (h i)]

theorem mem_piece_of_eq {l l' : Fin j → ℤ} (e : l = l') {x : K} (hx : x ∈ G.pc l) : x ∈ G.pc l' := e ▸ hx

theorem coeff_mem_piece_of_mul_eq (u v : Fin j → ℤ) : ∀ (n : ℕ) (p q r : MvPolynomial (Fin j) K), p.support.card ≤ n → q ≠ 0 →
    p * q = r → (∀ m, q.coeff m ∈ G.pc (exponentToDegree m + u)) → (∀ m, r.coeff m ∈ G.pc (exponentToDegree m + v)) →
    ∀ m, p.coeff m ∈ G.pc (exponentToDegree m + v - u) := by
  classical
  intro n
  induction n with
  | zero =>
    intro p q r hp _ _ _ _ m
    have : p = 0 := by
      rw [← MvPolynomial.support_eq_empty]; exact Finset.card_eq_zero.1 (Nat.le_zero.1 hp)
    rw [this, MvPolynomial.coeff_zero_apply]; exact (G.pc _).zero_mem
  | succ n ih =>
    intro p q r hp hq hpqr hqc hrc m
    by_cases hp0 : p = 0
    · rw [hp0, MvPolynomial.coeff_zero_apply]; exact (G.pc _).zero_mem
    let o : MonomialOrder (Fin j) := MonomialOrder.lex
    set dp := o.degree p with hdp
    set dq := o.degree q with hdq
    have hr : r.coeff (dp + dq) = p.coeff dp * q.coeff dq := by
      rw [← hpqr]
      exact MonomialOrder.coeff_mul_of_add_of_degree_le le_rfl le_rfl
    have hq0 : q.coeff dq ≠ 0 := by
      have := MonomialOrder.degree_mem_support (m := o) hq
      exact (MvPolynomial.mem_support_iff).1 this
    have hlc : p.coeff dp ∈ G.pc (exponentToDegree dp + v - u) := by
      have e1 : p.coeff dp = r.coeff (dp + dq) * (q.coeff dq)⁻¹ := by
        rw [hr, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
      rw [e1]
      refine mem_piece_of_eq G ?_ (G.mul _ _ _ _ (hrc (dp + dq)) (G.inv _ _ (hqc dq)))
      rw [exponentToDegree_add]; abel
    set c := p.coeff dp with hc
    set p' := p - monomial dp c with hp'
    have hcoef : ∀ m', m' ≠ dp → p'.coeff m' = p.coeff m' := by
      intro m' hm'
      rw [hp', AddMonoidAlgebra.coeff_sub_apply, coeff_monomial, if_neg (Ne.symm hm'), sub_zero]
    have hcdp : p'.coeff dp = 0 := by
      rw [hp', AddMonoidAlgebra.coeff_sub_apply, coeff_monomial, if_pos rfl, sub_self]
    have hsupp : p'.support ⊆ p.support.erase dp := by
      intro b hb
      have hb' := (MvPolynomial.mem_support_iff).1 hb
      have hbd : b ≠ dp := fun e => hb' (by rw [e]; exact hcdp)
      rw [Finset.mem_erase]
      refine ⟨hbd, (MvPolynomial.mem_support_iff).2 ?_⟩
      rw [← hcoef b hbd]; exact hb'
    have hdps : dp ∈ p.support := MonomialOrder.degree_mem_support hp0
    have hcard : p'.support.card ≤ n := by
      have := Finset.card_le_card hsupp
      rw [Finset.card_erase_of_mem hdps] at this
      omega
    have hr' : ∀ m', (r - monomial dp c * q).coeff m' ∈ G.pc (exponentToDegree m' + v) := by
      intro m'
      rw [AddMonoidAlgebra.coeff_sub_apply, coeff_monomial_mul']
      refine (G.pc _).sub_mem (hrc m') ?_
      split_ifs with hle
      · refine mem_piece_of_eq G ?_ (G.mul _ _ _ _ hlc (hqc (m' - dp)))
        rw [exponentToDegree_sub hle]; abel
      · exact (G.pc _).zero_mem
    have hpq' : p' * q = r - monomial dp c * q := by rw [hp', sub_mul, hpqr]
    by_cases hm : m = dp
    · rw [hm]; exact hlc
    · rw [← hcoef m hm]
      exact ih p' q _ hcard hq hpq' hqc hr' m

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.TorusCoactionNormalization
