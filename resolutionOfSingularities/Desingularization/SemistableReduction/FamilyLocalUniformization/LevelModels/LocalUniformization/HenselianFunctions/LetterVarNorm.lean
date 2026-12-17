import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.FiniteTrdegAdjoinParams
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem norm_letterVar (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (i : Fin X.e) : ‖Y.s' i‖ = 1 := by
  have h := Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e i))
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply, Fin.append_right, Fin.append_left, Fin.append_right] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem norm_distinguishedVar (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : ‖Y.u‖ = Y.ru := by
  rw [← coe_nnnorm, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar]

theorem nnnorm_letterVar_div_distinguishedVar_le_radius (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (i : Fin X.e) : ‖Y.s' i / Y.u‖₊ ≤ X.ρ := by
  have h : ‖Y.s' i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_letterVar, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_distinguishedVar]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have h2 : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    rw [div_le_iff₀ hr]
    linarith
  exact_mod_cast h

theorem norm_secondScale_mul_letterVar_div_le_one (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (i : Fin X.e) : ‖((X.ν₂ : K) : Ω) * (Y.s' i / Y.u)‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : (X.ρ : ℝ) * ‖((X.ν₂ : K) : Ω)‖ ≤ 1 := by exact_mod_cast X.ν_le.1
  have h2 : ‖Y.s' i / Y.u‖ ≤ X.ρ := by exact_mod_cast Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_letterVar_div_distinguishedVar_le_radius Y i
  nlinarith [norm_nonneg ((X.ν₂ : K) : Ω), norm_nonneg (Y.s' i / Y.u)]

theorem isAdmissiblePoint_evalPoint_restrictPoint (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) {e : ℕ} (t : Fin e → Ω) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.extendedMaximalIdeal (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C)) t) := by
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) _ (fun r => ⟨?_, fun hr => ?_⟩) t ht
  · have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring C r.2
    exact_mod_cast this
  · have : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((r : K) : Ω) < 1 := hr
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at this
    exact_mod_cast this

theorem isAdmissiblePoint_restrictPoint_span_norm_lt_one (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Ideal.span {f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C | ‖((f : K) : Ω)‖ < 1}) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C)) := by
  refine ⟨fun r => by have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring C r.2; exact_mod_cast this, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy hz)
  | smul r y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    have h1 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) r‖ ≤ 1 := by
      have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring C r.2
      exact_mod_cast this
    calc _ ≤ 1 * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
