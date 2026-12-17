import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.BasePoint
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem restrictToCenterSubring_val : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) (centerSubalgebraSupAdjoin X.C₂ a).val = restrictPoint K.val (centerSubring X.C₂) :=
  RingHom.ext restrictToCenterSubring_val_apply

theorem letterMove_basePoint_apply (hga : IsGaussTuple (normValuation Ω) K.val a 1) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (f : centerSubalgebraSupAdjoin X.C₁ a) (b : centerSubring X.C₁) (hf : (f : Ω) = ((b : K) : Ω)) :
    X.mΘ true s (basePoint X) f = X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b := by
  have e := letterMove_apply_eq_secondPointMap (X := X) (centerSubalgebraSupAdjoin X.C₂ a).val (isCentredPoint_val_secondChart hga) s hs f b hf
  rw [restrictToCenterSubring_val] at e
  exact e

theorem letterMove_basePoint_eq_comp (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (π : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω)
    (hπ1 : ∀ (z : centerSubalgebraSupAdjoin X.C₂ a) (f : K), (z : Ω) = f → π z = pushedPoint Y f)
    (hπ2 : ∀ i (z : centerSubalgebraSupAdjoin X.C₂ a), (z : Ω) = a i → π z = a i) :
    X.mΘ true (fun i => Y.s' i / Y.u) (basePoint X) = π.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)) := by
  have hs : ∀ i, ‖Y.s' i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y (fun i => (norm_scaledParams Y i).le)
  refine centerSubalgebraAdjoin_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_)
  · let b : centerSubring X.C₁ := ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing hf⟩, hf⟩
    rw [letterMove_basePoint_apply hga _ hs f b rfl, secondPointMap_eq_fourthPointMap hB _ hs b (Subring.inclusion (centerSubring_first_le_third X) b) rfl,
      ← Y.Q_eq (Subring.inclusion (centerSubring_first_le_third X) b) (IntermediateField.inclusion le_sup_left (b : K)) rfl,
      AlgHom.comp_apply]
    exact (hπ1 (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) f) (b : K) (by rw [Subalgebra.coe_inclusion])).symm
  · rw [((X.moves_apply_eq_of_mem_pointLevel_one (basePoint X) (pointLevel_antitone X (by norm_num) (basePoint_mem_pointLevel_six hga)) i f hf).1 true _ hs), basePoint_apply,
      AlgHom.comp_apply, hπ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)]
    exact hf

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
