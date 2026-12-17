import Desingularization.SemistableReduction.StableCharts.LetterMoveCloseBase
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem exists_isometry_letterMove_familyMove_eq (hB : LargeField k Ω) (htr : Algebra.trdeg k (adjoinTuple K a) < Cardinal.aleph0) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedEmbedding X) (hT : TransportAgreesAtBase Y) (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π)
    (s : Fin X.e → Ω) (hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (hsG' : IsGaussTuple (normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) s (fun _ => Y.ru⁻¹)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true s (X.mφ true t (S.val.comp (Subalgebra.inclusion (productChartRing_firstChart_le_localHenselization X hS)))) =
        ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion (productChartRing_firstChart_le_localHenselization X hS)) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  have hP₂ : ∀ x : adjoinTuple K a, ‖(((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) x‖ = ‖(x : Ω)‖ :=
    fun x => (FF t).iso _
  have hP₂a : ∀ i, (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) ⟨a i, mem_adjoinTuple i⟩ = a i :=
    fun i => (FF t).apply_param i
  obtain ⟨j₂, hj₂, hj₂P, hj₂z⟩ := exists_isometric_algEquiv_extend_of_isGaussTuple hB htr _ hP₂ (normalizedParameter Y) s _ hr hsG hsG'
  have e1 := familyMove_val_eq_toAlgEquiv_comp hB ha X hS true t
  have e2 := eq_comp_inclusion_comp_inclusion productChartRing_firstChart_le_secondChart (productChartRing_le_adjoinTuple X) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val)
    (X.mφ true t (S.val.comp (Subalgebra.inclusion (productChartRing_firstChart_le_localHenselization X hS)))) (fun f => by rw [e1]; rfl)
  refine ⟨j₂, hj₂, ?_⟩
  rw [e2]
  exact letterMove_eq_comp_point_of_isometric hB ha Y hT S (productChartRing_firstChart_le_localHenselization X hS) π hπ _ hP₂ hP₂a j₂ hj₂ hj₂P s hj₂z hsρ

theorem norm_point_toAlgEquiv_apply_eq (hB : LargeField k Ω) (htr : Algebra.trdeg k (adjoinTuple K a) < Cardinal.aleph0) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedEmbedding X) (hT : TransportAgreesAtBase Y) (hE : CloseExtensionProperty X) (hsol : ExistsGenericSolution Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π)
    (q : productChartRing X.C₁ a) (f' : S) (hf' : (f' : Ω) = (FF t).g q) :
    ‖π f'‖ = ‖π (Subalgebra.inclusion (productChartRing_firstChart_le_localHenselization X hS) q)‖ := by
  obtain ⟨s, hs0, hsρ, hsG'⟩ := hsol t
  have hP6 := val_mem_pointLevel_six hB ha X hS
  have hP5 := pointLevel_subset_of_le X (by norm_num : 5 ≤ 6) hP6
  have hPsi := (X.psi_def S (productChartRing_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_localHenselization_val hB ha X hS) t s (normalizedParameter Y) id (fun _ => rfl)).1 hs0
  have hk := X.close_k _ hP5 t s (normalizedParameter Y) hsρ (nnnorm_normalizedParameter_le_radius Y) hPsi
  have eP0 : S.val.comp (Subalgebra.inclusion (productChartRing_firstChart_le_localHenselization X hS)) =
      ((adjoinTuple K a).val).comp (Subalgebra.inclusion (productChartRing_firstChart_le_adjoinTuple X)) := by
    rw [val_comp_inclusion, intermediateField_val_comp_inclusion]
  obtain ⟨j₁, hj₁, hL⟩ := exists_isometry_letterMove_eq_of_isClose_base hB htr ha Y hT hE hsG S (productChartRing_firstChart_le_localHenselization X hS) π hπ _ _ eP0 hk
  obtain ⟨j₂, hj₂, hR⟩ := exists_isometry_letterMove_familyMove_eq hB htr ha Y hT hsG t S hS π hπ s hsρ hsG'
  have hch := familyMove_letterMove_cancel X t _ hP6 s (normalizedParameter Y) hsρ (nnnorm_normalizedParameter_le_radius Y)
  rw [hL, hR] at hch
  have hmeq := X.mφ_eq S (productChartRing_firstChart_le_localHenselization X hS) hS ((j₁ : Ω →ₐ[k] Ω).comp π) (isCentredPoint_isometry_comp hπ.1 j₁ hj₁) true t q f' hf'
  rw [hch] at hmeq
  have hn := congrArg (fun z : Ω => ‖z‖) hmeq
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj₁, hj₂] at hn
  exact hn.symm

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
