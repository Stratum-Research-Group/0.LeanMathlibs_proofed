import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.EqualizerSubalgebra
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericPushLiesOver
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem variables_mem_adjoinParams (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := by
  cases i using Fin.cases with
  | zero => rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_gaussVar Z
  | succ j => rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_succ]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.gaussVar_mem_adjoinParams Z j

theorem extensionEmbedding_variables (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Z.Qb ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.variables_mem_adjoinParams Z i⟩ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := by
  cases i using Fin.cases with
  | zero =>
    have e : (⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.variables_mem_adjoinParams Z 0⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) = ⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_gaussVar Z⟩ :=
      Subtype.ext (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero Z)
    rw [e, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_distinguishedVar Z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero]
  | succ j => exact (Z.Qb_b j _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_succ Z j)).trans (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_succ Z j).symm

theorem shiftedParameter_eq (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i = (Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i) / Y.u := by
  show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) i = _
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.specializedParam_identityPoint, sub_div]
  rfl

theorem nnnorm_shiftedParameter_le_radius (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (i : Fin X.e) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i‖₊ ≤ X.ρ := by
  have h1 : ‖Y.s' i / Y.u‖ ≤ X.ρ := by exact_mod_cast Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_letterVar_div_distinguishedVar_le_radius Y i
  have h2 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_distinguishedVar]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have hρ : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    have hc : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hc1 i
    rw [div_le_iff₀ hr]; nlinarith
  have e : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i = Y.s' i / Y.u - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.shiftedParameter_eq, sub_div]
  have : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i‖ ≤ X.ρ := by
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_neg]; exact h2
  exact_mod_cast this

variable {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}

theorem radiusVar_ne_zero (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Y.u ≠ 0 := by
  intro h
  have hn := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar Y
  rw [h, nnnorm_zero] at hn
  exact Y.ru_pos.ne hn

theorem apply_scaledShiftVar_eq_secondScale_mul_shiftedParameter (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ContainsPushedGenerators Y A) (c : Fin X.e → Polynomial k)
    (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ) (ψ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (huA : Y.u ∈ A)
    (hψQb : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c) i)
    (π₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (h1 : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂, ψ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA r) = π₂ ⟨((r : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X r.2⟩) (i : Fin X.e) :
    ψ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.scaledShiftVar hA i) = π₂ ⟨((X.ν₂ : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X X.ν₂.2⟩ * Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i := by
  have hu0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.radiusVar_ne_zero Y
  have e : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.scaledShiftVar hA i * ⟨Y.u, huA⟩ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg ψ e
  rw [map_mul, map_mul] at e2
  have hψu : ψ ⟨Y.u, huA⟩ = Y.u := by
    rw [hψQb ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.variables_mem_adjoinParams Z 0⟩ ⟨Y.u, huA⟩ (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbedding_variables, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero])]
    exact (hTh.2.2.2 0 _ rfl).trans (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero Z)
  have hψc : ψ ⟨Y.c i, hA.c i⟩ = Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i := by
    rw [hψd (Fin.natAdd N i) ⟨Y.c i, hA.c i⟩ (by rw [Fin.append_right])]
    simp [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues]
  have hh := h1 X.ν₂
  rw [hψu, hψc] at e2
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.shiftedParameter_eq]
  have e3 : ψ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.scaledShiftVar hA i) * Y.u = (ψ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA X.ν₂) * ((Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i) / Y.u)) * Y.u := by
    rw [e2]; field_simp
  rw [← hh]
  exact mul_right_cancel₀ hu0 e3

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
