import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.BaseParameter
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.SemistableReduction.StableCharts.NormValuationCase
import Desingularization.SemistableReduction.StableCharts.TowerExtensionCompatibility
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

namespace AdmissibleSpan

theorem isAdmissible_span_norm_lt_one : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (restrictPoint K.val (chartSubring X.C₄)) := by
  have hle : ∀ f : chartSubring X.C₄, ‖restrictPoint K.val (chartSubring X.C₄) f‖ ≤ 1 := fun f => by
    have h : ‖((f : K) : Ω)‖₊ ≤ 1 := ChartSubring.chartSubring_le_integer X.C₄ f.2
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
    calc ‖restrictPoint K.val (chartSubring X.C₄) x‖ * ‖restrictPoint K.val (chartSubring X.C₄) y‖
        ≤ 1 * ‖restrictPoint K.val (chartSubring X.C₄) y‖ :=
          mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

end AdmissibleSpan

theorem secondExtensionMap_baseParam_eq_embedding (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (b : chartSubring X.C₁) :
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * baseParam Y i) b =
      Y.Q (inclusion le_sup_left (b : K)) := by
  have h13 : chartSubring X.C₁ ≤ chartSubring X.C₃ :=
    (ChartSubring.chartSubring_mono (X.h₂ true).le.1.1).trans (ChartSubring.chartSubring_mono (X.h₃ true).le.1.1)
  have hs1 : ∀ i, ‖restrictPoint K.val (chartSubring X.C₄) X.ν₄ * baseParam Y i‖ ≤ 1 := fun i => by
    have hν : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ 1 := X.ν_le.2.2
    have hs : ‖baseParam Y i‖₊ ≤ X.ρ := nnnorm_baseParam_le_radius i
    have hprod : ‖((X.ν₄ : K) : Ω)‖₊ * ‖baseParam Y i‖₊ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs (zero_le)).trans (by rw [mul_comm]; exact hν)
    show ‖((X.ν₄ : K) : Ω) * baseParam Y i‖ ≤ 1
    rw [norm_mul]
    exact_mod_cast hprod
  have key := towerExtensionCompatible (X := X) hB inferInstance inferInstance inferInstance
    (restrictPoint K.val (chartSubring X.C₄)) AdmissibleSpan.isAdmissible_span_norm_lt_one (restrictPoint K.val (chartSubring X.C₂))
    (fun b b' h => by simp only [restrictPoint, RingHom.comp_apply, Subring.coe_subtype, h])
    (baseParam Y) nnnorm_baseParam_le_radius hs1 b (Subring.inclusion h13 b) rfl
  exact key.trans (Y.Q_eq (Subring.inclusion h13 b) (inclusion le_sup_left (b : K)) rfl).symm

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
