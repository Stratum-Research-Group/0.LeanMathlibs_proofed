import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PrimePowerNewton
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation

open WittVector Finset Polynomial

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_sub_teichmuller_coeff_zero_eq_mul (x : WittVector p O) :
    ∃ m : WittVector p O,
      x - WittVector.teichmuller p (x.coeff 0) = (p : WittVector p O) * m := by
  have hm : x - WittVector.teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, teichmuller_coeff_zero, sub_self]
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.1 hm
  exact ⟨m, by rw [← hm, mul_comm]⟩

theorem nontrivial (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Nontrivial O :=
  ⟨⟨0, 1, fun h => by have := congrArg V.v h; simp at this⟩⟩

theorem exists_teichmuller_approx_pow_sub_eq (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (ξ : WittVector p O)
    (z y s q ε : WittVector p O ⧸ Ideal.span {ξ})
    (hq : (p : WittVector p O ⧸ Ideal.span {ξ}) = s ^ (p - 1) * q)
    (hz : z ^ p - y = s ^ p * ε) :
    ∃ (r : O) (m : WittVector p O ⧸ Ideal.span {ξ}),
      (z + s * Ideal.Quotient.mk _ (WittVector.teichmuller p r)) ^ p - y =
        s ^ p * ((p : WittVector p O ⧸ Ideal.span {ξ}) * m) := by
  have := nontrivial V
  set φ := Ideal.Quotient.mk (Ideal.span {ξ}) with hφ
  have hl : ∀ i, ∃ G : WittVector p O, φ G = rescaledCoeff p z s q ε i :=
    fun i => Ideal.Quotient.mk_surjective _
  choose G hG using hl
  set Q : O[X] := X ^ p + ∑ i : Fin p, C ((G i).coeff 0) * X ^ (i : ℕ) with hQ
  have hdeg : degree (∑ i : Fin p, C ((G i).coeff 0) * X ^ (i : ℕ)) < p := degree_sum_fin_lt _
  have hmon : Q.Monic := monic_X_pow_add hdeg
  have hnd : 0 < Q.natDegree := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    exact hp.out.pos
  obtain ⟨r, hr⟩ := hAC Q hmon hnd
  set M : WittVector p O := WittVector.teichmuller p r ^ p +
    ∑ i : Fin p, G i * WittVector.teichmuller p r ^ (i : ℕ) with hM
  have hTr : WittVector.constantCoeff (WittVector.teichmuller p r) = r := by
    rw [WittVector.constantCoeff_apply, teichmuller_coeff_zero]
  have hM0 : WittVector.constantCoeff M = 0 := by
    rw [← hr, hM, hQ, map_add, map_pow, map_sum, eval_add, eval_pow, eval_X, eval_finsetSum]
    simp only [map_mul, map_pow, hTr, WittVector.constantCoeff_apply, eval_mul, eval_C,
      eval_pow, eval_X]
  have hMp : M ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff]; exact RingHom.mem_ker.2 hM0
  obtain ⟨m0, hm0⟩ := Ideal.mem_span_singleton'.1 hMp
  refine ⟨r, φ m0, ?_⟩
  rw [add_mul_pow_sub_eq_rescaledCoeff_sum hp.out z y s q ε (φ (WittVector.teichmuller p r)) hq hz]
  have hφM : φ M = φ (WittVector.teichmuller p r) ^ p +
      ∑ i ∈ range p, rescaledCoeff p z s q ε i * φ (WittVector.teichmuller p r) ^ i := by
    rw [hM, map_add, map_pow, map_sum,
      ← Fin.sum_univ_eq_sum_range
        (fun i => rescaledCoeff p z s q ε i * φ (WittVector.teichmuller p r) ^ i) p]
    refine congrArg (φ (WittVector.teichmuller p r) ^ p + ·) (sum_congr rfl (fun i _ => ?_))
    rw [map_mul, map_pow, hG]
  have key : φ (WittVector.teichmuller p r) ^ p +
      ∑ i ∈ range p, rescaledCoeff p z s q ε i * φ (WittVector.teichmuller p r) ^ i =
      (p : WittVector p O ⧸ Ideal.span {ξ}) * φ m0 := by
    rw [← hφM, ← hm0, map_mul, map_natCast, mul_comm]
  rw [key]

theorem teichmuller_eq_mul_and_natCast_eq_mul_mod_span (ξ : WittVector p O) (a : O) (w : WittVector p O) (hw : IsUnit w)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) :
    Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p a) =
        (p : WittVector p O ⧸ Ideal.span {ξ}) * (-(Ideal.Quotient.mk (Ideal.span {ξ}) w)) ∧
      (p : WittVector p O ⧸ Ideal.span {ξ}) =
        Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p a) *
        (-(Ideal.Quotient.mk (Ideal.span {ξ}) (↑hw.unit⁻¹ : WittVector p O))) := by
  set φ := Ideal.Quotient.mk (Ideal.span {ξ})
  have h0 : φ ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  replace h0 : φ (WittVector.teichmuller p a) +
      (p : WittVector p O ⧸ Ideal.span {ξ}) * φ w = 0 := by
    rw [← map_natCast φ, ← map_mul, ← map_add, ← hξ]; exact h0
  have hu : φ w * φ (↑hw.unit⁻¹ : WittVector p O) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  constructor
  · linear_combination h0
  · linear_combination (φ (↑hw.unit⁻¹ : WittVector p O)) * h0 -
      (p : WittVector p O ⧸ Ideal.span {ξ}) * hu

theorem exists_newton_step_lift_mod_span (ξ : WittVector p O) (a τ : O) (w : WittVector p O) (hw : IsUnit w)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w)
    (y yi : WittVector p O ⧸ Ideal.span {ξ}) (hy : y * yi = 1) (X : WittVector p O)
    (e : WittVector p O ⧸ Ideal.span {ξ})
    (hz : Ideal.Quotient.mk _ X ^ p - y =
      (p : WittVector p O ⧸ Ideal.span {ξ}) *
        Ideal.Quotient.mk _ (WittVector.teichmuller p τ) * e)
    (h1 : a ∣ τ) (h2 : a ^ 2 ∣ τ ^ (p - 1)) :
    ∃ (S : WittVector p O) (e' : WittVector p O ⧸ Ideal.span {ξ}),
      Ideal.Quotient.mk _ (X + WittVector.teichmuller p τ * S) ^ p - y =
        (p : WittVector p O ⧸ Ideal.span {ξ}) *
          Ideal.Quotient.mk _ (WittVector.teichmuller p (τ * a)) * e' := by
  set φ := Ideal.Quotient.mk (Ideal.span {ξ})
  obtain ⟨hν, -⟩ := teichmuller_eq_mul_and_natCast_eq_mul_mod_span ξ a w hw hξ
  obtain ⟨c, rfl⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have e1 : φ (WittVector.teichmuller p (a * c)) =
      φ (WittVector.teichmuller p a) * φ (WittVector.teichmuller p c) := by
    rw [map_mul, map_mul]
  have e2 : φ (WittVector.teichmuller p (a * c)) ^ (p - 1) =
      φ (WittVector.teichmuller p a) ^ 2 * φ (WittVector.teichmuller p d) := by
    rw [← map_pow, ← map_pow, hd, map_mul, map_mul, map_pow, map_pow]
  obtain ⟨e', he'⟩ := exists_newton_step_of_pow_sub_eq hp.out (φ X) y yi e _ _ _ _ _ hy hz e1 e2 hν
  obtain ⟨S, hS⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {ξ}) (-(e * yi * φ X))
  refine ⟨S, e', ?_⟩
  rw [map_add, map_mul, hS,
    show WittVector.teichmuller p (a * c * a) =
      WittVector.teichmuller p (a * c) * WittVector.teichmuller p a from map_mul _ _ _,
    map_mul φ]
  exact he'

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation
