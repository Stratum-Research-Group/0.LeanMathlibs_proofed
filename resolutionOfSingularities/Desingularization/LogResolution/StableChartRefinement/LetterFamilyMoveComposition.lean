import Desingularization.LogResolution.StableChartRefinement.FamilyLetterMoveChain
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem letterMove_familyMove_eq_comp (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (s : Fin X.e → Ω) (hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (hsG' : IsGaussTuple (normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) s (fun _ => Y.ru⁻¹)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true s (X.mφ true t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)))) =
        ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  have hP₂ : ∀ x : adjoinTuple K a, ‖(((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) x‖ = ‖(x : Ω)‖ :=
    fun x => (FF t).iso _
  have hP₂a : ∀ i, (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) ⟨a i, apply_mem_adjoinTuple i⟩ = a i :=
    fun i => (FF t).apply_param_eq i
  obtain ⟨j₂, hj₂, hj₂P, hj₂z⟩ := exists_algEquiv_extend_of_isGaussTuple hB htr _ hP₂ (normalizedParameter Y) s _ hr hsG hsG'
  have e1 := familyMove_val_eq_toAlgEquiv hB ha X hS true t
  have e2 := algHom_eq_comp_inclusion_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraAdjoin_le_adjoinTuple X) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val)
    (X.mφ true t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)))) (fun f => by rw [e1]; rfl)
  refine ⟨j₂, hj₂, ?_⟩
  rw [e2]
  exact letterMove_eq_comp_point hB ha Y hT S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ _ hP₂ hP₂a j₂ hj₂ hj₂P s hj₂z hsρ

theorem norm_apply_toAlgEquiv_eq (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X) (hsol : ExistsGenericSolution Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (q : centerSubalgebraSupAdjoin X.C₁ a) (f' : S) (hf' : (f' : Ω) = (FF t).g q) :
    ‖π f'‖ = ‖π (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) q)‖ := by
  obtain ⟨s, hs0, hsρ, hsG'⟩ := hsol t
  have hP6 := val_comp_mem_pointLevel_six hB ha X hS
  have hP5 := pointLevel_subset_of_le X (by norm_num : 5 ≤ 6) hP6
  have hPsi := (X.psi_def S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_val_localHenselization hB ha X hS) t s (normalizedParameter Y) id (fun _ => rfl)).1 hs0
  have hk := X.close_k _ hP5 t s (normalizedParameter Y) hsρ (nnnorm_normalizedParameter_le_radius Y) hPsi
  have eP0 : S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) =
      ((adjoinTuple K a).val).comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)) := by
    rw [subalgebra_val_comp_inclusion, intermediateField_val_comp_inclusion]
  obtain ⟨j₁, hj₁, hL⟩ := letterMove_normalizedParameter_eq_comp_of_isClose hB htr ha Y hT hE hsG S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ _ _ eP0 hk
  obtain ⟨j₂, hj₂, hR⟩ := letterMove_familyMove_eq_comp hB htr ha Y hT hsG t S hS π hπ s hsρ hsG'
  have hch := familyMove_letterMove_chain_eq X t _ hP6 s (normalizedParameter Y) hsρ (nnnorm_normalizedParameter_le_radius Y)
  rw [hL, hR] at hch
  have hmeq := X.mφ_eq S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS ((j₁ : Ω →ₐ[k] Ω).comp π) (isCentredPoint_comp_algEquiv hπ.1 j₁ hj₁) true t q f' hf'
  rw [hch] at hmeq
  have hn := congrArg (fun z : Ω => ‖z‖) hmeq
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj₁, hj₂] at hn
  exact hn.symm

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
