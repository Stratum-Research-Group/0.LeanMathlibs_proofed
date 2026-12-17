import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RefinedChartData
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace RecenteringSteps
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_eq_of_valuation_sub_lt_right {U c : Ω} (h : w (U - c) < w c) : w U = w c := by
  have e : U = c + (U - c) := by ring
  rw [e]; exact Valuation.map_add_eq_of_lt_left w h

theorem valuation_eq_of_valuation_sub_lt_left {U c : Ω} (h : w (U - c) < w U) : w c = w U := by
  have e : c = U + -(U - c) := by ring
  rw [e]; exact Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])

theorem infDist_le_valuation {κ : Subfield Ω} (l : IntermediateField κ Ω) (U : Ω) :
    infDist w U (l : Set Ω) ≤ w U := by
  have := ciInf_le (OrderBot.bddBelow (Set.range fun c : (l : Set Ω) => w (U - c)))
    (⟨0, l.zero_mem⟩ : (l : Set Ω))
  simpa [infDist] using this

variable (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1)
include hw

theorem div_mem_adicCompletion_of_sub_div_mem {U c : Ω} (hc : c ≠ 0) (h : (U - c) / c ∈ adicCompletion w R) : U / c ∈ adicCompletion w R := by
  have e : U / c = 1 + (U - c) / c := by field_simp; ring
  rw [e]; exact add_mem_adicCompletion w R (mem_adicCompletion_of_mem w R R.one_mem) h

theorem sub_div_mem_adicCompletion_of_mul {U c b : Ω} (hb : b ≠ 0) (h1 : (U - c) / b ∈ adicCompletion w R) (h2 : b / c ∈ adicCompletion w R) :
    (U - c) / c ∈ adicCompletion w R := by
  have e : (U - c) / c = ((U - c) / b) * (b / c) := by field_simp
  rw [e]; exact mul_mem_adicCompletion w R hw h1 h2

theorem div_mem_adicCompletion_of_div_mem_of_valuation_eq {V β' c : Ω} (hw' : w β' = w V) (h1 : V / β' ∈ adicCompletion w R) (h2 : β' / c ∈ adicCompletion w R) :
    V / c ∈ adicCompletion w R := by
  by_cases hb : β' = 0
  · have hV : V = 0 := by rw [hb, map_zero] at hw'; exact (Valuation.zero_iff w).1 hw'.symm
    rw [hV, zero_div]; exact mem_adicCompletion_of_mem w R R.zero_mem
  · have e : V / c = (V / β') * (β' / c) := by field_simp
    rw [e]; exact mul_mem_adicCompletion w R hw h1 h2

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_centerRing_of_mem_ambientSubring {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {f : Ω} (hf : f ∈ σ.ch.ambientSubring) : f ∈ σ.centerSubring :=
  Subring.subset_closure ⟨f, (le_sup_left : σ.ch.S.map σ.l.val ≤ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}) hf,
    1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩

theorem valuation_le_one_of_mem_ring {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) :
    ∀ y : d.R.toSubring, w (y : Ω) ≤ 1 := fun y => (d.dom ⟨y.1, y.2⟩).1

theorem kind_eq_zero_of_isRecentreStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsRecentreStepFull p w σ σ' rc) :
    rc.kind = 0 := h.1
theorem valuation_sub_recentre_lt_infDist_of_isRecentreStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsRecentreStepFull p w σ σ' rc) :
    w (σ.U - rc.c) < infDist w σ.U σ.l := h.2.2.2.2.2.2.2.2.1
theorem U_eq_sub_recentre_of_isRecentreStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsRecentreStepFull p w σ σ' rc) :
    σ'.U = σ.U - rc.c := h.2.2.2.2.2.2.2.2.2.2.1
theorem kind_eq_three_of_isAdjoinRootStep {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsAdjoinRootStep p w σ σ' rc) :
    rc.kind = 3 := h.1
theorem U_eq_of_isAdjoinRootStep {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsAdjoinRootStep p w σ σ' rc) :
    σ'.U = σ.U := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem kind_eq_one_of_isRamifiedStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsRamifiedStepFull p w σ σ' rc) :
    rc.kind = 1 := h.1
theorem valuation_sub_recentre_lt_of_isRamifiedStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsRamifiedStepFull p w σ σ' rc) :
    rc.c ≠ 0 → w (σ.U - rc.c) < w rc.c := h.2.1
theorem kind_eq_two_of_isExchangeStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsExchangeStepFull p w σ σ' rc) :
    rc.kind = 2 := h.1
theorem valuation_sub_recentre_lt_of_isExchangeStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsExchangeStepFull p w σ σ' rc) :
    rc.c ≠ 0 → w (σ.U - rc.c) < w rc.c := h.2.1
theorem b_ne_zero_of_isExchangeStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsExchangeStepFull p w σ σ' rc) :
    rc.b ≠ 0 := h.2.2.2.2.2.2.2.2.2.1
theorem valuation_b_eq_of_isExchangeStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsExchangeStepFull p w σ σ' rc) :
    w rc.b = w (σ.U - rc.c) := h.2.2.2.2.2.2.2.2.2.2.1
theorem sub_recentre_div_b_mem_of_isExchangeStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsExchangeStepFull p w σ σ' rc) :
    (σ.U - rc.c) / rc.b ∈ σ'.ch.ambientSubring := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem isMonomialFactorOfU_backwardMonomial_of_isStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} (h : IsStepFull p w σ σ' rc)
    {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) (β' βb : Ω)
    (hM1' : RefinesStateBoundary d σ'.toUniformizationState) (hM3' : IsMonomialFactorOfU d σ'.toUniformizationState β')
    (hmono : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (backwardMonomial σ rc β'))
    (hNP : QuotientsOfPairsIntegral d (stepPairsFull p w σ rc (backwardMonomial σ rc β') β' βb)) :
    IsMonomialFactorOfU d σ.toUniformizationState (backwardMonomial σ rc β') := by
  have hw := valuation_le_one_of_mem_ring d
  refine ⟨hmono, ?_⟩
  rcases h with h | h | h | h
  · have hk := kind_eq_zero_of_isRecentreStepFull h
    have hβ : backwardMonomial σ rc β' = rc.c := by simp [backwardMonomial, hk]
    have hlt : w (σ.U - rc.c) < w σ.U := lt_of_lt_of_le (valuation_sub_recentre_lt_infDist_of_isRecentreStepFull h) (infDist_le_valuation _ _)
    have hwc : w rc.c = w σ.U := valuation_eq_of_valuation_sub_lt_left hlt
    have hc0 : rc.c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hwc
      rw [← hwc] at hlt
      simp at hlt
    have hU' := U_eq_sub_recentre_of_isRecentreStepFull h
    have hpair : (β', rc.c) ∈ stepPairsFull p w σ rc (backwardMonomial σ rc β') β' βb :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, Or.inl rfl⟩))))))
    have hw' : w β' = w (σ.U - rc.c) := by rw [hM3'.2.1, hU']
    have h2 : β' / rc.c ∈ adicCompletion w d.R.toSubring := (hNP _ hpair hc0).1 (by rw [hw', hwc]; exact hlt.le)
    have h1 : (σ.U - rc.c) / β' ∈ adicCompletion w d.R.toSubring := by rw [← hU']; exact hM3'.2.2
    rw [hβ]
    exact ⟨hwc, div_mem_adicCompletion_of_sub_div_mem _ hw hc0 (div_mem_adicCompletion_of_div_mem_of_valuation_eq _ hw hw' h1 h2)⟩
  · have hk := kind_eq_three_of_isAdjoinRootStep h
    have hβ : backwardMonomial σ rc β' = β' := by simp [backwardMonomial, hk]
    have hU := U_eq_of_isAdjoinRootStep h
    rw [hβ]
    refine ⟨?_, ?_⟩
    · rw [← hU]; exact hM3'.2.1
    · rw [← hU]; exact hM3'.2.2
  · have hk := kind_eq_one_of_isRamifiedStepFull h
    by_cases hc : rc.c = 0
    · have hβ : backwardMonomial σ rc β' = σ.U := by simp [backwardMonomial, hk, hc]
      rw [hβ]
      refine ⟨rfl, ?_⟩
      by_cases hU0 : σ.U = 0
      · rw [hU0, zero_div]; exact mem_adicCompletion_of_mem w _ (Subring.zero_mem _)
      · rw [div_self hU0]; exact mem_adicCompletion_of_mem w _ (Subring.one_mem _)
    · have hβ : backwardMonomial σ rc β' = rc.c := by simp [backwardMonomial, hk, hc]
      have hlt := valuation_sub_recentre_lt_of_isRamifiedStepFull h hc
      have hpair : (σ.U - rc.c, rc.c) ∈ stepPairsFull p w σ rc (backwardMonomial σ rc β') β' βb :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, Or.inl rfl⟩)))))))
      rw [hβ]
      exact ⟨(valuation_eq_of_valuation_sub_lt_right hlt).symm, div_mem_adicCompletion_of_sub_div_mem _ hw hc ((hNP _ hpair hc).1 hlt.le)⟩
  · have hk := kind_eq_two_of_isExchangeStepFull h
    have hb0 := b_ne_zero_of_isExchangeStepFull h
    have hT : (σ.U - rc.c) / rc.b ∈ adicCompletion w d.R.toSubring := hM1'.1 (mem_adicCompletion_of_mem w _ (mem_centerRing_of_mem_ambientSubring (sub_recentre_div_b_mem_of_isExchangeStepFull h)))
    by_cases hc : rc.c = 0
    · have hβ : backwardMonomial σ rc β' = rc.b := by simp [backwardMonomial, hk, hc]
      rw [hβ]
      have hwb := valuation_b_eq_of_isExchangeStepFull h
      rw [hc, sub_zero] at hwb hT
      exact ⟨hwb, hT⟩
    · have hβ : backwardMonomial σ rc β' = rc.c := by simp [backwardMonomial, hk, hc]
      have hlt := valuation_sub_recentre_lt_of_isExchangeStepFull h hc
      have hpair : (rc.b, rc.c) ∈ stepPairsFull p w σ rc (backwardMonomial σ rc β') β' βb :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inl rfl⟩)))))))
      have hbc : rc.b / rc.c ∈ adicCompletion w d.R.toSubring :=
        (hNP _ hpair hc).1 (by rw [valuation_b_eq_of_isExchangeStepFull h]; exact hlt.le)
      rw [hβ]
      exact ⟨(valuation_eq_of_valuation_sub_lt_right hlt).symm, div_mem_adicCompletion_of_sub_div_mem _ hw hc (sub_div_mem_adicCompletion_of_mul _ hw hb0 hT hbc)⟩

end RecenteringSteps

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RecenteringSteps in
theorem backwardMonomialOkOfNamedPairs : BackwardMonomialOkOfNamedPairs.{u} p := by
  intro Ω _ _ _ w _ κ₀ K₀ n r₀ d₀ ψ _ _ σ σ' rc h κ N τ d β' βb _ hM1' hM3' hmono hNP
  exact isMonomialFactorOfU_backwardMonomial_of_isStepFull h d β' βb hM1' hM3' hmono hNP

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
