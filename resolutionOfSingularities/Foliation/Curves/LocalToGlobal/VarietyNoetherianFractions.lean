import Foliation.Curves.LocalToGlobal.VarietyNoetherianTransfer
import Foliation.Curves.LocalToGlobal.VeryGoodCentreStatement

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification GlobalStep Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def NoetherianWithIntegralFractions (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (Co : Finset E) (α s : E → E),
    GaloisChartHypotheses S.affineRing (fun a => ‖S.residueEval a‖) Ch.idealGenerators (S.kummerExtension c) (S.chartInterKummer c M) Co (S.chartMonomialCoord c) α s →
    IsNoetherianRing (S.centreLocalRing c M) ∧
      ∀ z ∈ S.chartInterKummer c M, ∃ a b : E, a ∈ S.kummerExtension c ∧ IsIntegral (S.centreLocalRing c M) a ∧
        b ∈ S.kummerExtension c ∧ IsIntegral (S.centreLocalRing c M) b ∧ b ≠ 0 ∧ b⁻¹ ∈ S.chartInterKummer c M ∧ z = a / b

theorem noetherianWithIntegralFractions_of_existsGaloisStableBlowupOverChart {K : Type u} [Field K] [Algebra k K] [CharZero k] (hA5 : ExistsGaloisStableBlowupOverChart.{u})
    (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) (w : SeminormPoint k K)
    (hw : w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints)
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (ι : K →ₐ[k] E) (A₀ : Subalgebra k K) (b : Fin Ch.numIdealGenerators → K)
    (hS : S.IsStandard) (hK : ∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x)
    (hA₀ : IsAffineChart A₀) (hAW : spec A₀ ⊆ W) (hcen : ∃ R ∈ spec A₀, w.HasCenter R) (hSA : S.affineRing = A₀.map ι)
    (hwv : ∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a)
    (hb : ∀ j, b j ∈ A₀ ∧ (∀ R ∈ spec A₀, b j ∈ β R) ∧ Ch.idealGenerators j = ι (b j))
    (hgen : ∀ f ∈ A₀, (∀ R ∈ spec A₀, f ∈ β R) →
      ∃ a : Fin Ch.numIdealGenerators → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j) :
    NoetherianWithIntegralFractions S Ch := fun c M Co α s hH =>
  ⟨isNoetherianRing_chartInterKummer_inf_functionField hA5 W hW β hβ w hw S Ch ι A₀ b hS hK hA₀ hAW hcen hSA hwv hb hgen c M Co α s hH,
    exists_integral_fraction_of_mem_chartInterKummer hA5 W hW β hβ w hw S Ch ι A₀ b hS hK hA₀ hAW hcen hSA hwv hb hgen c M Co α s hH⟩

end Foliation.Curves.LocalToGlobal
