import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.EpsilonNearness
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace LogJacobianInfimum
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem infLogJacobianValuation_eq_sInf (C : MonomialChart w K) : C.infLogJacobianValuation =
    sInf {a | ∃ (C' : MonomialChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J} := rfl

theorem infLogJacobianValuation_le {C C' : MonomialChart w K} {J : Ω} (h : C.IsDominatedBy C') (hJ : C.IsLogJacobian C' J) :
    C.infLogJacobianValuation ≤ w J :=
  csInf_le (OrderBot.bddBelow _) ⟨C', J, h, hJ, rfl⟩

theorem valuation_pos_of_isMonomial {C : MonomialChart w K} {f : Ω} (h : C.IsMonomial f) : 0 < w f := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
  exact h.ne_zero

end LogJacobianInfimum

open Desingularization.SemistableReduction.Charts.LogJacobianInfimum in
theorem expNegEpsMonotoneTendstoOne_of_logJacobian {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hJ : Desingularization.SemistableReduction.LocalMonomialization.LogJacobianProperties k Ω w) (hJ' : LogJacobianExistsUniqueMul k Ω w) (hO : LocalMonomializationSingleModelAndDirected k Ω w) : ExpNegEpsMonotoneTendstoOne k Ω w := by
  intro K hK C
  have pos : IsFullValuation w K → 0 < C.infLogJacobianValuation := by
    rintro ⟨C₀, h₀⟩
    obtain ⟨D, hCD, hC₀D⟩ := (hO K).2 hK C C₀
    obtain ⟨J₀, -, -, -, e₀⟩ := hJ K hK C₀ D hC₀D
    obtain ⟨J, -, hm, -, e⟩ := hJ K hK C D hCD
    have hD : 0 < D.infLogJacobianValuation := by
      rw [e₀] at h₀
      exact pos_iff_ne_zero.2 fun h => by rw [h, mul_zero] at h₀; exact lt_irrefl 0 h₀
    rw [e]
    exact mul_pos (valuation_pos_of_isMonomial hm) hD
  refine ⟨?_, ?_, pos, ?_⟩
  · obtain ⟨J, hl, -, hm, -⟩ := hJ K hK C C (MonomialChart.IsDominatedBy.refl C)
    exact (infLogJacobianValuation_le (MonomialChart.IsDominatedBy.refl C) hl).trans (C.valuation_le_one hm)
  · intro C' hCC'
    obtain ⟨J, -, -, hm, e⟩ := hJ K hK C C' hCC'
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (C'.valuation_le_one hm)
  · intro hF θ hθ
    have h0 := pos hF
    rcases eq_zero_or_pos θ with rfl | hθ0
    · exact ⟨C, MonomialChart.IsDominatedBy.refl C, h0⟩
    have hlt : C.infLogJacobianValuation < C.infLogJacobianValuation / θ := by
      rw [lt_div_iff₀ hθ0]
      exact mul_lt_of_lt_one_right h0 hθ
    have hne : {a | ∃ (C' : MonomialChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J}.Nonempty := by
      obtain ⟨J, hl, -⟩ := hJ K hK C C (MonomialChart.IsDominatedBy.refl C)
      exact ⟨_, C, J, MonomialChart.IsDominatedBy.refl C, hl, rfl⟩
    rw [infLogJacobianValuation_eq_sInf] at hlt
    obtain ⟨_, ⟨C', J', hCC', hl', rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    rw [← infLogJacobianValuation_eq_sInf] at hlt'
    obtain ⟨J, hl, hm, -, e⟩ := hJ K hK C C' hCC'
    have hw : w J' = w J := by
      rcases ((hJ' K C C' hCC').2 J hl).2.2.1 J' hl' with h | h
      · rw [h]
      · rw [h, Valuation.map_neg]
    rw [hw, lt_div_iff₀ hθ0, e] at hlt'
    exact ⟨C', hCC', lt_of_mul_lt_mul_left hlt' (by positivity)⟩

end Desingularization.SemistableReduction.Charts
