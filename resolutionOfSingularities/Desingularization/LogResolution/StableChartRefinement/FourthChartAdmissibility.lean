import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ScaledParameters
import Desingularization.LogResolution.StableChartRefinement.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.ThetaExtensionCompatibility
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace FourthChartAdmissibility

theorem isAdmissible_span_norm_lt_one_fourthChart : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (restrictPoint K.val (centerSubring X.C₄)) := by
  have hle : ∀ f : centerSubring X.C₄, ‖restrictPoint K.val (centerSubring X.C₄) f‖ ≤ 1 := fun f => by
    have : ‖((f : K) : Ω)‖₊ ≤ 1 := ChartCompatibility.centerSubring_le_integer X.C₄ f.2
    exact_mod_cast this
  refine ⟨hle, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖restrictPoint K.val (centerSubring X.C₄) x‖ * ‖restrictPoint K.val (centerSubring X.C₄) y‖ ≤ 1 * ‖restrictPoint K.val (centerSubring X.C₄) y‖ :=
          mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

end FourthChartAdmissibility

theorem secondPointMap_evalPoint_eq_embedding (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (b : centerSubring X.C₁) :
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * scaledParameters Y i) b =
      Y.Q (inclusion le_sup_left (b : K)) := by
  have h13 : centerSubring X.C₁ ≤ centerSubring X.C₃ :=
    (ChartCompatibility.centerSubring_mono (X.h₂ true).le.1.1).trans (ChartCompatibility.centerSubring_mono (X.h₃ true).le.1.1)
  have hs1 : ∀ i, ‖restrictPoint K.val (centerSubring X.C₄) X.ν₄ * scaledParameters Y i‖ ≤ 1 := fun i => by
    have hν : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ 1 := X.ν_le.2.2
    have hs : ‖scaledParameters Y i‖₊ ≤ X.ρ := nnnorm_scaledParameters_le_radius i
    have : ‖((X.ν₄ : K) : Ω)‖₊ * ‖scaledParameters Y i‖₊ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs (zero_le)).trans (by rw [mul_comm]; exact hν)
    show ‖((X.ν₄ : K) : Ω) * scaledParameters Y i‖ ≤ 1
    rw [norm_mul]
    exact_mod_cast this
  have key := thetaExtensionsCompatible (X := X) hB inferInstance inferInstance inferInstance
    (restrictPoint K.val (centerSubring X.C₄)) FourthChartAdmissibility.isAdmissible_span_norm_lt_one_fourthChart (restrictPoint K.val (centerSubring X.C₂))
    (fun b b' h => by simp only [restrictPoint, RingHom.comp_apply, Subring.coe_subtype, h])
    (scaledParameters Y) nnnorm_scaledParameters_le_radius hs1 b (Subring.inclusion h13 b) rfl
  exact key.trans (Y.Q_eq (Subring.inclusion h13 b) (inclusion le_sup_left (b : K)) rfl).symm

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
