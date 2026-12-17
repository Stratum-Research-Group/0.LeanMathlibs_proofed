import Foliation.AllRanks.Local.Slicing.EnlargementTakingRoots

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Polynomial

section EqR2

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]
variable {κ : IntermediateField k E} {R : Subalgebra k E} {W : Type} [Finite W] {y : W → R}
  (hR : IsHenselizationAtOrigin κ R y) (V : ValuationSubring E) (hac : IsAlgClosed E) (hRV : ∀ z ∈ R, z ∈ V)
  (hRdom : ∀ z ∈ R, V.valuation z = 1 → z⁻¹ ∈ R)
  (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
include hR hRV hRdom

theorem valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin : ∀ c ∈ κ, c ≠ 0 → V.valuation c = 1 := by
  intro c hc hc0
  have h1 : c ∈ R := hR.1 c hc
  have h2 : c⁻¹ ∈ R := hR.1 _ (κ.inv_mem hc)
  haveI := isLocalRing_of_isHenselizationAtOrigin hR
  have hu : IsUnit (⟨c, h1⟩ : R) := IsUnit.of_mul_eq_one (⟨c⁻¹, h2⟩ : R) (Subtype.ext (mul_inv_cancel₀ hc0))
  exact valuation_eq_one_of_isUnit_subalgebra V hRV hu

theorem valuation_var_lt_one_of_isHenselizationAtOrigin : ∀ v, V.valuation ((y v : R) : E) < 1 := by
  haveI := isLocalRing_of_isHenselizationAtOrigin hR
  obtain ⟨_, _, hy, _, _⟩ := hR
  exact fun v => valuation_lt_one_of_mem_maximalIdeal V hRV hRdom (hy v)

theorem eq_hensLocalPolyAtOrigin :
    R = hensLocalPolyAtOrigin V hac htriv (valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hR V hRV hRdom) (valuation_var_lt_one_of_isHenselizationAtOrigin hR V hRV hRdom) (algebraicIndependent_vars_of_isHenselizationAtOrigin hR) := by
  haveI := isLocalRing_of_isHenselizationAtOrigin hR
  apply le_antisymm
  · exact le_henselianSubring_of_isHenselizationAtOrigin hR V hac hRV (valuation_var_lt_one_of_isHenselizationAtOrigin hR V hRV hRdom) _ (fun c hc => mem_hensLocalPolyAtOrigin_of_mem_coeffField hc) hensLocalPolyAtOrigin_le_valuationSubring hensLocalPolyAtOriginVar (fun v => rfl)
      (fun v => (mem_maximalIdeal_hensLocalPolyAtOrigin_iff _).2 (valuation_var_lt_one_of_isHenselizationAtOrigin hR V hRV hRdom v))
  · obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hR
    haveI := hHL
    refine hensLocalPolyAtOrigin_le_of_henselian R hRV hRdom ?_
    rintro _ ⟨p, q, hq0, hq1, rfl⟩
    have hA : ∀ r : MvPolynomial W κ, MvPolynomial.aeval (fun v => ((y v : R) : E)) r ∈ R := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simpa using hk a a.2
      | add p q hp hq => rw [_root_.map_add]; exact R.add_mem hp hq
      | mul_X p v hp => rw [_root_.map_mul, MvPolynomial.aeval_X]; exact R.mul_mem hp (y v).2
    rw [div_eq_mul_inv]
    refine R.mul_mem (hA p) (hRdom _ (hA q) ?_)
    exact valuation_aeval_eq_one_of_constantCoeff_ne_zero V (valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin ⟨hk, hHL, hy, hspan, hUP⟩ V hRV hRdom) (valuation_var_lt_one_of_isHenselizationAtOrigin ⟨hk, hHL, hy, hspan, hUP⟩ V hRV hRdom) hq0

end EqR2

section CDC

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem derivation_aeval_sub_derivative_mul_mem_of_mem {N : Subalgebra k E} (J : Submodule N E) (D : Derivation k E E) {A : Type*} [CommRing A]
    [Algebra A E] (hAN : ∀ a : A, algebraMap A E a ∈ N) (hAJ : ∀ a : A, D (algebraMap A E a) ∈ J) {z : E}
    (hz : z ∈ N) (P : Polynomial A) : D (aeval z P) - aeval z (derivative P) * D z ∈ J := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : D (aeval z (p + q)) - aeval z (derivative (p + q)) * D z =
        (D (aeval z p) - aeval z (derivative p) * D z) + (D (aeval z q) - aeval z (derivative q) * D z) := by
      simp only [_root_.map_add, derivative_add]; ring
    rw [e]; exact J.add_mem hp hq
  | monomial n a =>
    have e : D (aeval z (monomial n a)) - aeval z (derivative (monomial n a)) * D z =
        z ^ n * D (algebraMap A E a) := by
      simp only [aeval_monomial, derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, _root_.map_mul, _root_.map_natCast]
        push_cast
        ring
    rw [e]
    exact J.smul_mem (⟨z ^ n, N.pow_mem hz n⟩ : N) (hAJ a)

variable {V : ValuationSubring E} {hac : IsAlgClosed E} {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
  {K : IntermediateField k E} {W : Type} [Finite W] {x : W → E}
  {hK1 : ∀ c ∈ K, c ≠ 0 → V.valuation c = 1} {hx : ∀ v, V.valuation (x v) < 1} {hind : AlgebraicIndependent K x}

theorem chartDerivationCriterion_hensLocalPolyAtOrigin {d : ℕ} (tt : Fin d → E) (hF : IntermediateField.adjoin k (Set.range tt) ≤ K)
    (hKalg : ∀ c ∈ K, IsIntegral (IntermediateField.adjoin k (Set.range tt)) c)
    (J : Submodule (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) E) (D : Derivation k E E)
    (htt : ∀ j, D (tt j) ∈ J) (hxJ : ∀ v, D (x v) ∈ J) :
    ∀ z ∈ hensLocalPolyAtOrigin V hac htriv hK1 hx hind, D z ∈ J := by
  have hsm : ∀ (r : E) (hr : r ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind)) {z : E}, z ∈ J → r * z ∈ J := fun r hr z hz => J.smul_mem (⟨r, hr⟩ : (hensLocalPolyAtOrigin V hac htriv hK1 hx hind)) hz
  have hKR : ∀ c ∈ K, c ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := fun c hc => mem_hensLocalPolyAtOrigin_of_mem_coeffField hc

  have hFJ : ∀ c ∈ IntermediateField.adjoin k (Set.range tt), D c ∈ J := by
    intro c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact htt j
    | algebraMap c => rw [Derivation.map_algebraMap]; exact J.zero_mem
    | add a b _ _ ha hb => rw [_root_.map_add]; exact J.add_mem ha hb
    | inv a ha' ha =>
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact hsm _ ((hensLocalPolyAtOrigin V hac htriv hK1 hx hind).neg_mem ((hensLocalPolyAtOrigin V hac htriv hK1 hx hind).pow_mem (hKR _ (hF ((IntermediateField.adjoin k (Set.range tt)).inv_mem ha'))) 2)) ha
    | mul a b ha' hb' ha hb =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact J.add_mem (hsm _ (hKR _ (hF ha')) hb) (hsm _ (hKR _ (hF hb')) ha)

  have hKJ : ∀ c ∈ K, D c ∈ J := by
    intro c hc
    have hint := hKalg c hc
    have hsep : (minpoly (IntermediateField.adjoin k (Set.range tt)) c).Separable := (minpoly.irreducible hint).separable
    have hd0 : aeval c (derivative (minpoly (IntermediateField.adjoin k (Set.range tt)) c)) ≠ 0 :=
      hsep.aeval_derivative_ne_zero (minpoly.aeval _ c)
    have hcK : ∀ P : Polynomial (IntermediateField.adjoin k (Set.range tt)), aeval c P ∈ K := by
      intro P
      rw [aeval_eq_sum_range]
      refine K.sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact K.mul_mem (hF (P.coeff i).2) (pow_mem hc i)
    have h1 := derivation_aeval_sub_derivative_mul_mem_of_mem J D (A := IntermediateField.adjoin k (Set.range tt)) (fun a => hKR _ (hF a.2))
      (fun a => hFJ _ a.2) (hKR c hc) (minpoly _ c)
    rw [minpoly.aeval, _root_.map_zero, zero_sub] at h1
    have h2 : aeval c (derivative (minpoly (IntermediateField.adjoin k (Set.range tt)) c)) * D c ∈ J := by
      simpa using J.neg_mem h1
    have h3 := hsm _ (hKR _ (K.inv_mem (hcK (derivative (minpoly (IntermediateField.adjoin k (Set.range tt)) c))))) h2
    rwa [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at h3

  have hpol : ∀ p : MvPolynomial W K, D (MvPolynomial.aeval x p) ∈ J ∧ MvPolynomial.aeval x p ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using ⟨hKJ _ a.2, hKR _ a.2⟩
    | add p q hp hq => rw [_root_.map_add, _root_.map_add]; exact ⟨J.add_mem hp.1 hq.1, (hensLocalPolyAtOrigin V hac htriv hK1 hx hind).add_mem hp.2 hq.2⟩
    | mul_X p v hp =>
      rw [_root_.map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨J.add_mem (hsm _ hp.2 (hxJ v)) (hsm _ (var_mem_hensLocalPolyAtOrigin v) hp.1), (hensLocalPolyAtOrigin V hac htriv hK1 hx hind).mul_mem hp.2 (var_mem_hensLocalPolyAtOrigin v)⟩
  have hSJ : ∀ s ∈ localPolyAtOrigin K x, D s ∈ J := by
    rintro _ ⟨p, q, hq0, hq1, rfl⟩
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hqi : (MvPolynomial.aeval x q)⁻¹ ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := inv_mem_hensLocalPolyAtOrigin_of_valuation_eq_one _ (hpol q).2 (valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1 hx hq0)
    exact hsm _ ((hensLocalPolyAtOrigin V hac htriv hK1 hx hind).pow_mem hqi 2) (J.sub_mem (hsm _ (hpol q).2 (hpol p).1) (hsm _ (hpol p).2 (hpol q).1))

  rintro z ⟨η, hη, hzη⟩
  have hSR : ∀ s ∈ localPolyAtOrigin K x, s ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := fun s hs => localPolyAtOrigin_le_hensLocalPolyAtOrigin hs
  have hηR : η ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := locV_le_henselizationAlongValuation hη (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra _ η)
  have hηJ : D η ∈ J := by
    have h1 := derivation_aeval_sub_derivative_mul_mem_of_mem J D (A := localPolyAtOrigin K x) (fun a => hSR _ a.2) (fun a => hSJ _ a.2) hηR
      (minpoly (localPolyAtOrigin K x) η)
    rw [minpoly.aeval, _root_.map_zero, zero_sub] at h1
    have h2 : aeval η (derivative (minpoly (localPolyAtOrigin K x) η)) * D η ∈ J := by simpa using J.neg_mem h1
    have hdR : aeval η (derivative (minpoly (localPolyAtOrigin K x) η)) ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) :=
      Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) (fun s hs => hSR s hs) hηR _
    have hd1 : V.valuation (aeval η (derivative (minpoly (localPolyAtOrigin K x) η))) = 1 := hη.1.2
    have h3 := hsm _ (inv_mem_hensLocalPolyAtOrigin_of_valuation_eq_one _ hdR hd1) h2
    rwa [← mul_assoc, inv_mul_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hd1), one_mul] at h3
  obtain ⟨P, Q, hQ, rfl⟩ := hzη
  have hPJ : ∀ P : Polynomial (localPolyAtOrigin K x), D (aeval η P) ∈ J ∧ aeval η P ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := by
    intro P
    have h1 := derivation_aeval_sub_derivative_mul_mem_of_mem J D (A := localPolyAtOrigin K x) (fun a => hSR _ a.2) (fun a => hSJ _ a.2) hηR P
    have h2 : aeval η (derivative P) * D η ∈ J := hsm _ (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) (fun s hs => hSR s hs) hηR _) hηJ
    refine ⟨?_, Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) (fun s hs => hSR s hs) hηR P⟩
    have := J.add_mem h1 h2
    simpa using this
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hQi : (aeval η Q)⁻¹ ∈ (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := inv_mem_hensLocalPolyAtOrigin_of_valuation_eq_one _ (hPJ Q).2 hQ
  exact hsm _ ((hensLocalPolyAtOrigin V hac htriv hK1 hx hind).pow_mem hQi 2) (J.sub_mem (hsm _ (hPJ Q).2 (hPJ P).1) (hsm _ (hPJ P).2 (hPJ Q).1))

end CDC

end Foliation.AllRanks.Local.Slicing
