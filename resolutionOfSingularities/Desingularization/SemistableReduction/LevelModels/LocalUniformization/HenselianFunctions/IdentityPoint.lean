import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusActionDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParametersMemHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_le_one_of_mem_productChartRing {K' : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) K') (ha : ∀ i, ‖a i‖ ≤ 1) : ∀ f ∈ productChartRing C a, ‖f‖ ≤ 1 := by
  let O : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ hx (norm_nonneg _) hy
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      algebraMap_mem' := fun c => by
        have h : ‖algebraMap k Ω (c : k)‖₊ ≤ 1 := c.2
        show ‖algebraMap k Ω (c : k)‖ ≤ 1
        exact_mod_cast h }
  have hB : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ O := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · have := normValuation_le_one_of_mem_ring C f hf
      show ‖f‖ ≤ 1
      exact_mod_cast this
    · rintro _ ⟨i, rfl⟩; exact ha i
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have h1' : ‖h‖ = 1 := by have : ‖h‖₊ = 1 := h1; exact congrArg NNReal.toReal this
  rw [norm_div, h1', div_one]; exact hB hg

theorem val_eq_val_comp_inclusion (B B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : B ≤ B') : B.val = B'.val.comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun _ => rfl

theorem isCentredPoint_val_secondChart (ha : ∀ i, ‖a i‖ ≤ 1) :
    IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (productChartRing X.C₂ a).val :=
  ⟨fun f => ⟨norm_le_one_of_mem_productChartRing X.C₂ ha f f.2, id⟩, fun i f hf => by simp only [Subalgebra.coe_val]; rw [hf]⟩

theorem identityPoint_fst_eq_val (Z : LaterGaussExtension Y) : (BallDynamics.identityPoint Z).1 = (productChartRing X.C₁ a).val := rfl

theorem isRestrictionOfPoint_identityPoint (Z : LaterGaussExtension Y) (ha : ∀ i, ‖a i‖ ≤ 1) :
    IsRestrictionOfPoint X (BallDynamics.identityPoint Z).1 := by
  rw [identityPoint_fst_eq_val]
  exact ⟨productChartRing_firstChart_le_secondChart X, (productChartRing X.C₂ a).val, isCentredPoint_val_secondChart ha, val_eq_val_comp_inclusion _ _ _⟩

theorem comp_productChartRing_val_of_fixes (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f = f) (ha : ∀ i, h (a i) = a i) (C : ValuationChart (normValuation Ω) K) :
    (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (h : Ω →ₐ[k] Ω)).comp (productChartRing C a).val = (productChartRing C a).val :=
  productChartRing_algHom_ext C _ _ (fun f hf => hK f (mem_intermediateField_of_mem_ring C f hf)) (fun i => ha i)

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
