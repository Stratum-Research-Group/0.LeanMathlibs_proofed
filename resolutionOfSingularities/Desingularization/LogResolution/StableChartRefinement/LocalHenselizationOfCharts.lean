import Desingularization.LogResolution.StableChartRefinement.ExtensionOfClosePoints
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem centerSubalgebraAdjoin_secondChart_le_localHenselization (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    centerSubalgebraSupAdjoin X.C₂ a ≤ S := fun z hz => by
  rw [← SetLike.mem_coe, hS]
  exact LocalHenselization.mem_localHenselization (fun c hc => centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X (mem_centerRing_of_isCenterOfFiniteType X.G₁ c hc))) hz

theorem centerSubalgebraAdjoin_firstChart_le_localHenselization (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    centerSubalgebraSupAdjoin X.C₁ a ≤ S := centerSubalgebraAdjoin_firstChart_le_secondChart.trans (centerSubalgebraAdjoin_secondChart_le_localHenselization X hS)

theorem norm_le_one_of_mem_localHenselization (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (f : S) : ‖(f : Ω)‖ ≤ 1 := by
  have hf : (f : Ω) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) := by
    rw [← hS]
    exact f.2
  exact (NormValuationCompleteness.norm_le_one_and_exists_close_of_mem_localHenselization (norm_le_one_of_mem_centerSubalgebraAdjoin hB ha X.C₂) hf).1

theorem isCentredPoint_val_localHenselization (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) : IsCentredPoint S X.C₂.x S.val :=
  ⟨fun f => ⟨norm_le_one_of_mem_localHenselization hB ha X hS f, id⟩, fun i f hf => by simp [hf]⟩

theorem isCentredPoint_comp_algEquiv {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : B →ₐ[k] Ω} (hπ : IsCentredPoint B x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) : IsCentredPoint B x ((j : Ω →ₐ[k] Ω).comp π) :=
  ⟨fun f => by simpa [hj] using hπ.1 f, fun i f hf => by simpa [hj] using hπ.2 i f hf⟩

theorem familyMove_val_eq_toAlgEquiv (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (b : Bool) (t : Fin n) :
    X.mφ b t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS))) =
      ((((if b then (FF t).g else (FF t).g.symm) : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val).comp
        (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)) := by
  have hmeq := X.mφ_eq S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_val_localHenselization hB ha X hS) b t
  apply algHom_ext_firstChart X
  · intro f hf
    have hmem : (if b then (FF t).g else (FF t).g.symm) f ∈ S := by
      rw [← SetLike.mem_coe, hS]
      cases b
      · exact (X.g_mem t f hf).2
      · exact (X.g_mem t f hf).1
    rw [hmeq ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨_, hmem⟩ rfl]
    rfl
  · intro i
    have hmem : a i ∈ S := centerSubalgebraAdjoin_firstChart_le_localHenselization X hS (apply_mem_centerSubalgebraAdjoin X.C₁ i)
    rw [hmeq ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, hmem⟩ (ChartPointTower.IsometricLetterExtension.toAlgEquiv_ite_symm_apply_tuple (FF t) b i).symm]
    show a i = (if b then (FF t).g else (FF t).g.symm) (a i)
    exact (ChartPointTower.IsometricLetterExtension.toAlgEquiv_ite_symm_apply_tuple (FF t) b i).symm

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
