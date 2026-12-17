import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.BoundaryMonomialValuation
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
universe u
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]
  (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hP : ExistsUniquePointOfCoordinates k Ω w) (hRg : ChartIsRegularLocalRing k Ω w)
include hw hP hRg

theorem exists_inUnitBall_lt_valuation_apply_lt (C : MonomialChart w K) (h : C.R) (hh : h ∉ Ideal.span (Set.range (boundaryParam C))) (hh1 : w (h : Ω) < 1)
    {L₀ : ℝ≥0} (hL : L₀ < 1) : ∃ Q₁ Q₂ : C.R →ₐ[k] Ω, InUnitBall w C.R C.x Q₁ ∧ (∀ i, Q₁ (boundaryParam C i) = C.x i) ∧
      InUnitBall w C.R C.x Q₂ ∧ (∀ i, Q₂ (boundaryParam C i) = C.x i) ∧ L₀ < w (Q₁ h) ∧ w (Q₁ h) < w (Q₂ h) := by
  obtain ⟨d, hd⟩ := exists_inUnitBall_valuation_apply_eq_pow hw hP hRg C h hh
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      obtain ⟨Q, hQb, -, hQ⟩ := hd 0 (by simp) (by rw [h0, pow_zero]; exact supNormBoundaryParam_lt_one C)
      rw [h0, pow_zero] at hQ
      have hsplit : Q h = (Q h - h) + h := by ring
      have h2 : w (Q h) < 1 := by
        rw [hsplit]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt (hQb.1 h) hh1)
      exact absurd hQ h2.ne
    · exact h0
  have hh0 : 0 < w (h : Ω) := by
    refine (Valuation.pos_iff w).2 fun h0 => hh ?_
    have hz : h = 0 := Subtype.ext h0
    rw [hz]; exact Submodule.zero_mem _
  obtain ⟨τ₁, hτ₁, h1⟩ := exists_valuation_lt_one_and_lt_pow hh0 hh1 (max_lt hL (supNormBoundaryParam_lt_one C)) hd0
  have hτ₁d : w τ₁ ^ d < 1 := pow_lt_one₀ zero_le hτ₁ hd0.ne'
  obtain ⟨τ₂, hτ₂, h2⟩ := exists_valuation_lt_one_and_lt_pow hh0 hh1 (max_lt (max_lt hL (supNormBoundaryParam_lt_one C)) hτ₁d) hd0
  obtain ⟨Q₁, hQ₁b, hQ₁x, hQ₁⟩ := hd τ₁ hτ₁ (lt_of_le_of_lt (le_max_right _ _) h1)
  obtain ⟨Q₂, hQ₂b, hQ₂x, hQ₂⟩ := hd τ₂ hτ₂
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) h2)
  refine ⟨Q₁, Q₂, hQ₁b, hQ₁x, hQ₂b, hQ₂x, ?_, ?_⟩
  · rw [hQ₁]; exact lt_of_le_of_lt (le_max_left _ _) h1
  · rw [hQ₁, hQ₂]; exact lt_of_le_of_lt (le_max_right _ _) h2

theorem exists_inUnitBall_lt_valuation_apply (C : MonomialChart w K) (h : C.R) (hh : h ∉ Ideal.span (Set.range (boundaryParam C)))
    {L₀ : ℝ≥0} (hL : L₀ < 1) : ∃ Q : C.R →ₐ[k] Ω, InUnitBall w C.R C.x Q ∧ (∀ i, Q (boundaryParam C i) = C.x i) ∧
      L₀ < w (Q h) := by
  rcases lt_or_eq_of_le (valuation_le_one C h) with hh1 | hh1
  · obtain ⟨Q₁, -, hQ₁b, hQ₁x, -, -, h1, -⟩ := exists_inUnitBall_lt_valuation_apply_lt hw hP hRg C h hh hh1 hL
    exact ⟨Q₁, hQ₁b, hQ₁x, h1⟩
  · exact ⟨C.R.val, inUnitBall_val C, fun i => rfl, by simpa [hh1] using hL⟩

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
