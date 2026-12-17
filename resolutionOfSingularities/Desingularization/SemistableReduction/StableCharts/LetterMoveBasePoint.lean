import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.BasePoint
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem restrictToChartRing_val_eq_restrictPoint : restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) (productChartRing X.C₂ a).val = restrictPoint K.val (chartSubring X.C₂) :=
  RingHom.ext restrictToChartRing_val_apply

theorem letterMove_basePoint_apply_eq_secondExtensionMap (hga : IsGaussTuple (normValuation Ω) K.val a 1) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (f : productChartRing X.C₁ a) (b : chartSubring X.C₁) (hf : (f : Ω) = ((b : K) : Ω)) :
    X.mΘ true s (basePoint X) f = X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b := by
  have e := letterMove_apply_eq_secondExtensionMap (X := X) (productChartRing X.C₂ a).val (isCentredPoint_val_productChartRing_secondChart hga) s hs f b hf
  rw [restrictToChartRing_val_eq_restrictPoint] at e
  exact e

theorem letterMove_basePoint_eq_comp_inclusion (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Y : PushedEmbedding X)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (π : productChartRing X.C₂ a →ₐ[k] Ω)
    (hπ1 : ∀ (z : productChartRing X.C₂ a) (f : K), (z : Ω) = f → π z = baseEmbedding Y f)
    (hπ2 : ∀ i (z : productChartRing X.C₂ a), (z : Ω) = a i → π z = a i) :
    X.mΘ true (fun i => Y.s' i / Y.u) (basePoint X) = π.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) := by
  have hs : ∀ i, ‖Y.s' i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y (fun i => (norm_pushVariables Y i).le)
  refine productChartRing_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_)
  · let b : chartSubring X.C₁ := ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_localRing hf⟩, hf⟩
    rw [letterMove_basePoint_apply_eq_secondExtensionMap hga _ hs f b rfl, secondExtensionMap_eq_fourthExtensionMap hB _ hs b (Subring.inclusion (chartSubring_firstChart_le_thirdChart X) b) rfl,
      ← Y.Q_eq (Subring.inclusion (chartSubring_firstChart_le_thirdChart X) b) (IntermediateField.inclusion le_sup_left (b : K)) rfl,
      AlgHom.comp_apply]
    exact (hπ1 (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f) (b : K) (by rw [Subalgebra.coe_inclusion])).symm
  · rw [((X.moves_apply_coordinate_eq (basePoint X) (pointLevel_antitone X (by norm_num) (basePoint_mem_pointLevel_six hga)) i f hf).1 true _ hs), basePoint_apply,
      AlgHom.comp_apply, hπ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)]
    exact hf

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
