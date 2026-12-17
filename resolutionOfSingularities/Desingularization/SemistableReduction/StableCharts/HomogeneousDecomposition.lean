import Desingularization.SemistableReduction.StableCharts.MonomialValuationBounds
open MvPolynomial
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

theorem exists_eq_mem_span_add_eval_isHomogeneous {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] {r c : ℕ}
    (x : Fin r → S) (y : Fin c → S)
    (hy : Ideal.span (Set.range y) ≤ IsLocalRing.maximalIdeal S)
    (hm : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y))
    (h : S) (hh : h ∉ Ideal.span (Set.range x)) :
    ∃ (d : ℕ) (a : S) (P : MvPolynomial (Fin c) S), a ∈ Ideal.span (Set.range x) ∧ P.IsHomogeneous d ∧
      (∃ β, P.coeff β ∉ IsLocalRing.maximalIdeal S) ∧ h = a + eval y P := by
  classical
  set Ix := Ideal.span (Set.range x)
  set Iy := Ideal.span (Set.range y)
  set m := IsLocalRing.maximalIdeal S
  have hK : ∃ n, h ∉ Ix ⊔ Iy ^ n := by
    have hI := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := S) (M := S ⧸ Ix) (I := m)
      (IsLocalRing.maximalIdeal.isMaximal S).ne_top
    have h0 : (Ideal.Quotient.mk Ix h) ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have : ∃ n, (Ideal.Quotient.mk Ix h) ∉ (m ^ n • ⊤ : Submodule S (S ⧸ Ix)) := by
      by_contra hall
      push Not at hall
      apply h0
      have hmem : (Ideal.Quotient.mk Ix h) ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule S (S ⧸ Ix)) :=
        Submodule.mem_iInf _ |>.2 hall
      rw [hI] at hmem
      exact (Submodule.mem_bot _).1 hmem
    obtain ⟨n, hn⟩ := this
    refine ⟨n, fun hmem => hn ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hmem
    have hb' : b ∈ m ^ n := Ideal.pow_right_mono hy n hb
    rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).2 ha, zero_add]
    have : (Ideal.Quotient.mk Ix b) = b • (1 : S ⧸ Ix) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hb' Submodule.mem_top
  set n₀ := Nat.find hK
  have hn₀ : h ∉ Ix ⊔ Iy ^ n₀ := Nat.find_spec hK
  have hpos : n₀ ≠ 0 := by
    intro h0; rw [h0, pow_zero, Ideal.one_eq_top, sup_top_eq] at hn₀; exact hn₀ Submodule.mem_top
  set d := n₀ - 1
  have hd : h ∈ Ix ⊔ Iy ^ d := by
    have := Nat.find_min hK (show d < n₀ by omega)
    simpa using this
  have hd1 : h ∉ Ix ⊔ Iy ^ (d + 1) := by rwa [show d + 1 = n₀ by omega]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hd
  obtain ⟨P, hP, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous y b).1 hb
  refine ⟨d, a, P, ha, hP, ?_, rfl⟩
  by_contra hall
  push Not at hall
  apply hd1
  refine Submodule.add_mem _ (Submodule.mem_sup_left ha) ?_
  rw [eval_eq']
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hmono : (∏ i, y i ^ β i) ∈ Iy ^ d := by
    rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
    refine ⟨monomial β 1, isHomogeneous_monomial _ ?_, ?_⟩
    · have := hP (mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Finsupp.degree_eq_sum] using this
    · simp [eval_monomial, Finsupp.prod_fintype]
  have hle : (Ix ⊔ Iy) * Iy ^ d ≤ Ix ⊔ Iy ^ (d + 1) := by
    rw [Ideal.sup_mul]
    exact sup_le_sup Ideal.mul_le_left (by rw [pow_succ'])
  exact hle (Ideal.mul_mem_mul (hm (hall β)) hmono)

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
