import Desingularization.SemistableReduction.StableCharts.TorusActionOnDisc
import Desingularization.SemistableReduction.StableCharts.BallNormTransferFamilies
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem norm_le_one_of_mem_productChartRing (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {K' : IntermediateField k Ω}
    (C : MonomialChart (normValuation Ω) K') (ha : ∀ i, ‖a i‖ ≤ 1) : ∀ f ∈ productChartRing C a, ‖f‖ ≤ 1 := by
  let O : Subalgebra k Ω :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ hx (norm_nonneg _) hy
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      algebraMap_mem' := fun c => by
        by_cases hc : c = 0
        · simp [hc]
        · exact (hw c hc).le }
  have hB : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ O := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · have := normValuation_le_one_of_mem_localRing C f hf
      show ‖f‖ ≤ 1
      exact_mod_cast this
    · rintro _ ⟨i, rfl⟩; exact ha i
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have h1' : ‖h‖ = 1 := by have : ‖h‖₊ = 1 := h1; exact congrArg NNReal.toReal this
  rw [norm_div, h1', div_one]; exact hB hg

theorem val_eq_val_comp_inclusion (B B' : Subalgebra k Ω) (h : B ≤ B') : B.val = B'.val.comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun _ => rfl

theorem isCenteredPoint_val_productChartRing_secondChart (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (ha : ∀ i, ‖a i‖ ≤ 1) :
    IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (productChartRing X.C₂ a).val :=
  ⟨fun f => ⟨norm_le_one_of_mem_productChartRing hw X.C₂ ha f f.2, id⟩, fun i f hf => by simp only [Subalgebra.coe_val]; rw [hf]⟩

theorem identityPoint_eq_productChartRing_val (Z : LaterGaussExtension Y) : (TowerExtensions.identityPoint Z).1 = (productChartRing X.C₁ a).val := rfl

theorem isRestrictionOfSecondChartPoint_identityPoint (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (Z : LaterGaussExtension Y) (ha : ∀ i, ‖a i‖ ≤ 1) :
    IsRestrictionOfSecondChartPoint X (TowerExtensions.identityPoint Z).1 := by
  rw [identityPoint_eq_productChartRing_val]
  exact ⟨productChartRing_first_le_second X, (productChartRing X.C₂ a).val, isCenteredPoint_val_productChartRing_secondChart hw ha, val_eq_val_comp_inclusion _ _ _⟩

theorem comp_val_productChartRing_of_fixes (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f = f) (ha : ∀ i, h (a i) = a i) (C : MonomialChart (normValuation Ω) K) :
    (h : Ω →ₐ[k] Ω).comp (productChartRing C a).val = (productChartRing C a).val :=
  algHom_productChartRing_ext C _ _ (fun f hf => hK f (mem_of_mem_localRing C f hf)) (fun i => ha i)

end
end AutomorphismPoints
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
