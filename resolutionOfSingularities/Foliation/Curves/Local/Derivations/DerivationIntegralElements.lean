import Foliation.Curves.Local.Derivations.ChartCoordinateDerivations

universe u

open Polynomial

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem derivation_eval_eq_derivative_add_coeff {A : Type*} [Field A] [Algebra k A] (D : Derivation k A A) (q : A[X]) (a : A) :
    D (q.eval a) = q.derivative.eval a * D a +
      ∑ i ∈ Finset.range (q.natDegree + 1), a ^ i * D (q.coeff i) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp),
    _root_.map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  ring

theorem derivation_apply_mem_of_isIntegral [CharZero k] {L : IntermediateField k Ω} (D : Derivation k L L)
    {E M : IntermediateField k Ω} (hEM : E ≤ M) (hML : M ≤ L)
    (hD : ∀ x (hx : x ∈ E), ((D ⟨x, hML (hEM hx)⟩ : L) : Ω) ∈ M) {a : Ω} (haM : a ∈ M)
    (hint : IsIntegral E a) : ((D ⟨a, hML haM⟩ : L) : Ω) ∈ M := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set p := minpoly E a with hp
  let φ : E →+* L := (IntermediateField.inclusion (hEM.trans hML)).toRingHom
  set q := p.map φ with hq
  set a' : L := ⟨a, hML haM⟩
  have hcoe : ∀ r : E[X], (((r.map φ).eval a' : L) : Ω) = Polynomial.aeval a r := by
    intro r
    rw [Polynomial.eval_map, Polynomial.aeval_def]
    have := Polynomial.hom_eval₂ r φ (L.val.toRingHom) a'
    have hc : (L.val.toRingHom).comp φ = algebraMap E Ω := RingHom.ext fun _ => rfl
    rw [hc] at this
    exact this
  have h0 : q.eval a' = 0 := by
    apply Subtype.ext
    rw [hq, hcoe]
    simp [hp, minpoly.aeval]
  have hd : q.derivative.eval a' ≠ 0 := by
    intro h
    have h' := congrArg (fun z : L => (z : Ω)) h
    simp only [hq, Polynomial.derivative_map] at h'
    rw [hcoe] at h'
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval E a)
      (by simpa using h')
  have key := derivation_eval_eq_derivative_add_coeff D q a'
  rw [h0, _root_.map_zero] at key
  have hsol : D a' = -(∑ i ∈ Finset.range (q.natDegree + 1), a' ^ i * D (q.coeff i)) /
      q.derivative.eval a' := by
    field_simp
    linear_combination -key
  have hMsum : ((∑ i ∈ Finset.range (q.natDegree + 1), a' ^ i * D (q.coeff i) : L) : Ω) ∈ M := by
    push_cast
    refine sum_mem fun i _ => mul_mem (pow_mem haM _) ?_
    have hci : q.coeff i = ⟨(p.coeff i : Ω), hML (hEM (p.coeff i).2)⟩ := by
      rw [hq, Polynomial.coeff_map]; rfl
    rw [hci]; exact hD _ (p.coeff i).2
  have hMd : ((q.derivative.eval a' : L) : Ω) ∈ M := by
    rw [hq, Polynomial.derivative_map, hcoe, Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact mul_mem (hEM ((Polynomial.derivative p).coeff i).2) (pow_mem haM _)
  rw [hsol]
  have : ((-(∑ i ∈ Finset.range (q.natDegree + 1), a' ^ i * D (q.coeff i)) /
      q.derivative.eval a' : L) : Ω) = -((∑ i ∈ Finset.range (q.natDegree + 1),
        a' ^ i * D (q.coeff i) : L) : Ω) / ((q.derivative.eval a' : L) : Ω) := by
    push_cast; ring
  rw [this]
  exact div_mem (neg_mem hMsum) hMd

end Foliation.Curves.Local.Derivations
