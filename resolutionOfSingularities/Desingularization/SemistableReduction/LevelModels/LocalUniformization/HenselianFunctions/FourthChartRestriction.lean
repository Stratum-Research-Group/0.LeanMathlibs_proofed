import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionIdentity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleExtensions
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace FourthChartRestriction

theorem isAdmissiblePoint_restrictPoint_fourthChart : IsAdmissiblePoint (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (restrictPoint K.val (chartSubring X.C₄)) := by
  have hle : ∀ f : chartSubring X.C₄, ‖restrictPoint K.val (chartSubring X.C₄) f‖ ≤ 1 := fun f => by
    have h : ‖((f : K) : Ω)‖₊ ≤ 1 := ChartSubringScaling.chartSubring_le_integer X.C₄ f.2
    exact_mod_cast h
  refine ⟨hle, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖restrictPoint K.val (chartSubring X.C₄) x‖ * ‖restrictPoint K.val (chartSubring X.C₄) y‖ ≤ 1 * ‖restrictPoint K.val (chartSubring X.C₄) y‖ :=
          mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

end FourthChartRestriction

theorem secondExtension_evalPoint_baseParam_eq_embedding (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (b : chartSubring X.C₁) :
    X.T₂ true (evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * baseParam Y i) b =
      Y.Q (inclusion le_sup_left (b : K)) := by
  have h13 : chartSubring X.C₁ ≤ chartSubring X.C₃ :=
    (ChartSubringScaling.chartSubring_mono (X.h₂ true).le.1.1).trans (ChartSubringScaling.chartSubring_mono (X.h₃ true).le.1.1)
  have hs1 : ∀ i, ‖restrictPoint K.val (chartSubring X.C₄) X.ν₄ * baseParam Y i‖ ≤ 1 := fun i => by
    have hν : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ 1 := X.ν_le.2.2
    have hs : ‖baseParam Y i‖₊ ≤ X.ρ := nnnorm_baseParam_le_radius i
    have h : ‖((X.ν₄ : K) : Ω)‖₊ * ‖baseParam Y i‖₊ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs (zero_le)).trans (by rw [mul_comm]; exact hν)
    show ‖((X.ν₄ : K) : Ω) * baseParam Y i‖ ≤ 1
    rw [norm_mul]
    exact_mod_cast h
  have key := extensionsCompatible (X := X) hB inferInstance inferInstance inferInstance
    (restrictPoint K.val (chartSubring X.C₄)) FourthChartRestriction.isAdmissiblePoint_restrictPoint_fourthChart (restrictPoint K.val (chartSubring X.C₂))
    (fun b b' h => by simp only [restrictPoint, RingHom.comp_apply, Subring.coe_subtype, h])
    (baseParam Y) nnnorm_baseParam_le_radius hs1 b (Subring.inclusion h13 b) rfl
  exact key.trans (Y.Q_eq (Subring.inclusion h13 b) (inclusion le_sup_left (b : K)) rfl).symm

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
