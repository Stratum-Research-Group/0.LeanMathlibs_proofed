import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace StabilizingChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isSemiInvariant_div {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) {z₁ z₂ : Ω}
    (h₁ : Φ.IsSemiInvariant z₁) (h₂ : Φ.IsSemiInvariant z₂) (hz : z₂ ≠ 0) : Φ.IsSemiInvariant (z₁ / z₂) := by
  obtain ⟨χ₁, hχ₁, e₁⟩ := h₁
  obtain ⟨χ₂, hχ₂, e₂⟩ := h₂
  have hg : Φ.g z₂ ≠ 0 := (map_ne_zero_iff Φ.g Φ.g.injective).2 hz
  have hχ : χ₂ ≠ 0 := by rintro rfl; rw [e₂, mul_zero] at hg; exact hg rfl
  refine ⟨χ₁ / χ₂, IntermediateField.div_mem _ hχ₁ hχ₂, ?_⟩
  rw [map_div₀, e₁, e₂, mul_div_mul_comm]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem norm_aeval_div_eq_one (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {L : IntermediateField k Ω} {u₁ u₂ : Ω} {r : ℝ≥0} (hr : 0 < r) (hu₂ : u₂ ∈ L) (hn₂ : ‖u₂‖₊ = r)
    (hG : IsGaussTuple (normValuation Ω) L.val ![u₁] ![r]) (g : Polynomial k) (hg : g ≠ 0) :
    ‖Polynomial.aeval (u₁ / u₂) g‖ = 1 := by
  classical
  have hn₁ : ‖u₁‖₊ = r := by simpa [normValuation_apply] using hG.1 0
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; simp at hn₂; exact hr.ne' hn₂.symm
  have hx : ‖u₁ / u₂‖ = 1 := by
    rw [norm_div, ← coe_nnnorm, ← coe_nnnorm u₂, hn₁, hn₂, div_self (by exact_mod_cast hr.ne')]
  set e := g.natDegree
  have hup : ‖Polynomial.aeval (u₁ / u₂) g‖ ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [Algebra.smul_def, norm_mul, norm_pow, hx, one_pow, mul_one]
    by_cases hc : g.coeff i = 0
    · simp [hc]
    · rw [htriv _ hc]
  let v₂ : L := ⟨u₂, hu₂⟩
  let p : MvPolynomial (Fin 1) L := ∑ i ∈ Finset.range (e + 1),
    MvPolynomial.monomial (Finsupp.single 0 i) (algebraMap k L (g.coeff i) * v₂ ^ (e - i))
  have hcoeff : p.coeff (Finsupp.single 0 e) = algebraMap k L g.leadingCoeff := by
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, (Finsupp.single_injective _).eq_iff]
    rw [Finset.sum_ite_eq' _ _ (fun i => algebraMap k L (g.coeff i) * v₂ ^ (e - i)), if_pos (by simp)]
    rw [Nat.sub_self, pow_zero, mul_one]; rfl
  have heval : MvPolynomial.eval₂ (L.val : L →+* Ω) ![u₁] p = u₂ ^ e * Polynomial.aeval (u₁ / u₂) g := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    simp only [p, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hie : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Finsupp.prod_single_index (by simp)]
    simp only [map_mul, map_pow, Matrix.cons_val_fin_one, Algebra.smul_def]
    rw [show (L.val : L →+* Ω) (algebraMap k L (g.coeff i)) = algebraMap k Ω (g.coeff i) from
      L.val.commutes _, show (L.val : L →+* Ω) v₂ = u₂ from rfl, div_pow, pow_sub₀ _ hu₂0 hie]
    field_simp
  have hlow := hG.2 p (Finsupp.single 0 e)
  rw [hcoeff, heval] at hlow
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg
  have h1 : normValuation Ω (L.val (algebraMap k L g.leadingCoeff)) = 1 := by
    rw [normValuation_apply, show L.val (algebraMap k L g.leadingCoeff) = algebraMap k Ω g.leadingCoeff from L.val.commutes _]
    exact NNReal.eq (by simpa using htriv _ hlc)
  simp only [h1, one_mul, Fin.prod_univ_one, Matrix.cons_val_fin_one, Finsupp.single_eq_same, normValuation_apply,
    nnnorm_mul, nnnorm_pow, hn₂] at hlow
  have hre : (0 : ℝ≥0) < r ^ e := pow_pos hr e
  have : (1 : ℝ≥0) ≤ ‖Polynomial.aeval (u₁ / u₂) g‖₊ := by
    refine le_of_mul_le_mul_left (a := r ^ e) ?_ hre
    rw [mul_one]; exact hlow
  have : (1 : ℝ) ≤ ‖Polynomial.aeval (u₁ / u₂) g‖ := by exact_mod_cast this
  linarith

end StabilizingChart
end Desingularization.LogResolution.PushedBall
