import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MovedIdentityUnitBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem exists_norm_eq_one_forall_norm_sub_eq_one [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : IsLargeExtension k Ω) (S : Finset Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    ∃ c : Ω, ‖c‖ = 1 ∧ ∀ s ∈ S, ‖c - s‖ = 1 := by
  classical
  have htr : Algebra.trdeg k (⊥ : IntermediateField k Ω) < Cardinal.aleph0 := by
    have : Algebra.IsAlgebraic k (⊥ : IntermediateField k Ω) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 x.2
      have : x = algebraMap k _ c := Subtype.ext hc.symm
      rw [this]; exact isAlgebraic_algebraMap c
    rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos
  obtain ⟨b, hG⟩ := hB.gauss ⊥ htr (S.card + 1) (fun _ => 1) (fun _ => one_pos)
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => by
    have h := hG.1 i
    have h' : ‖b i‖₊ = 1 := h
    have := congrArg NNReal.toReal h'
    simpa using this
  have hsep : ∀ i j, i ≠ j → 1 ≤ ‖b i - b j‖ := by
    intro i j hij
    have h := hG.2 (MvPolynomial.X i - MvPolynomial.X j) (Finsupp.single i 1)
    have hc : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin (S.card + 1)) (⊥ : IntermediateField k Ω)).coeff
        (Finsupp.single i 1) = 1 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X, if_pos rfl,
        if_neg (fun h => hij (Finsupp.single_left_injective one_ne_zero h).symm), sub_zero]
    rw [hc] at h
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at h
    simp only [map_one, one_pow, Finset.prod_const_one, mul_one] at h
    have h' : (1 : ℝ≥0) ≤ ‖b i - b j‖₊ := h
    have := NNReal.coe_le_coe.2 h'
    simpa using this
  by_contra hcon
  push Not at hcon
  have hclose : ∀ i, ∃ s : S, ‖b i - s‖ < 1 := by
    intro i
    obtain ⟨s, hs, hne⟩ := hcon (b i) (hb1 i)
    refine ⟨⟨s, hs⟩, lt_of_le_of_ne ?_ hne⟩
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hb1 i).le (by rw [norm_neg]; exact hS s hs))
  choose F hF using hclose
  have hinj : Function.Injective F := by
    intro i j h
    by_contra hne
    have h1 := hsep i j hne
    have heq : b i - b j = (b i - (F j : Ω)) + -(b j - (F j : Ω)) := by ring
    have h2 := hF i
    rw [h] at h2
    have h4 := IsUltrametricDist.norm_add_le_max (b i - (F j : Ω)) (-(b j - (F j : Ω)))
    rw [← heq, norm_neg] at h4
    exact absurd (h1.trans h4) (not_le.2 (max_lt h2 (hF j)))
  have := Fintype.card_le_of_injective F hinj
  simp at this

variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem hasUnitFlowCoeff_of_no_flowTranslate_off_finite [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : IsLargeExtension k Ω) (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz1 : ‖(z : Ω)‖ < 1) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominatorsOver A₀)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hα : FlowCoeffsIntegral A C (z : Ω))
    (hS : ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') :
    HasUnitFlowCoeff A C (z : Ω) := by
  by_contra hβ
  obtain ⟨S, hS1, hSb⟩ := hS
  obtain ⟨c, hc, hcS⟩ := exists_norm_eq_one_forall_norm_sub_eq_one hB S hS1
  have hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω)) := fun f =>
    tendsToZero_scaledCoeff A (z : Ω) C hα hβ hSg A₀ hA₀ hDen hz1 (toField C f) f.2
  exact hSb C.R.val (UnitBallMonomials.isInUnitBall_val C) c hc hcS
    ⟨movedIdentityHom A C z hα hnull hc.le, isInUnitBall_movedIdentityHom A C z hα hnull hc hβ, isFlowTranslate_movedIdentityHom A C z hα hnull hc.le Z hZ hSg⟩

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
