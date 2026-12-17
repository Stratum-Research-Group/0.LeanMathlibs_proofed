import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.GaussVariablesTopologicalClosure
import Desingularization.SemistableReduction.EquivariantFamilies.ScaledSecondExtensionClosure
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleBasic
open IntermediateField MvPolynomial Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation Desingularization.SemistableReduction.EquivariantActions.ChartExtension
namespace FieldRangeEnvelope
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem specializationMap_comp_inclusion_base_mem_topologicalClosure [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hth : IsSpecializationMap Z j c ϑ) (x : K) :
    (ϑ.comp (IntermediateField.inclusion (base_le_adjoinTuple_gaussVariables Z))) x ∈ topologicalClosure (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
  have hwN : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => NNReal.eq (hB.triv c hc)
  have hu0 : Y.u ∈ adjoinTuple K ![Y.u] :=
    (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
  exact Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear.algHom_mem_closure_of_eq_scaledSecondExtension (henselianValuesMemHenselization_of_isAlgClosed hwN) Y (polynomialConstants Z j c) (norm_polynomialConstants_le_one hB.triv Z hj c) _ (base_le_adjoinTuple_gaussVariables Z)
    (adjoinTuple_parameter_le_adjoinTuple_gaussVariables Z hu0) (polynomialConstants_mem_adjoinTuple_gaussVariables Z j c) _ (comp_inclusion_apply_eq_scaledSecondExtension Z c ϑ hth) x

theorem specializationMap_comp_inclusion_parameter_eq (Z : LaterGaussExtension Y) {j : Fin Z.m} (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (hth : IsSpecializationMap Z j c ϑ) (f' : adjoinTuple K ![Y.u]) (hf : (f' : Ω) = Y.u) :
    (ϑ.comp (IntermediateField.inclusion (adjoinTuple_parameter_le_adjoinTuple_gaussVariables Z))) f' = Y.u := by
  rw [AlgHom.comp_apply]
  have h1 : ((IntermediateField.inclusion (adjoinTuple_parameter_le_adjoinTuple_gaussVariables Z) f' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = parameterAndGaussVariables Z 0 := by
    rw [IntermediateField.coe_inclusion, hf, Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.variables_zero]
  have := hth.2 0 _ h1
  rw [this, Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.variables_zero]

theorem specializationMap_comp_inclusion_adjoin_mem_topologicalClosure [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hth : IsSpecializationMap Z j c ϑ) :
    ∀ x, (ϑ.comp (IntermediateField.inclusion (adjoinTuple_parameter_le_adjoinTuple_gaussVariables Z))) x ∈ topologicalClosure (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
  refine Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms.adjoinTuple_algHom_mem _ _ (fun f f' hf => ?_) (fun i f' hf => ?_)
  · have e : (ϑ.comp (IntermediateField.inclusion (adjoinTuple_parameter_le_adjoinTuple_gaussVariables Z))) f' = (ϑ.comp (IntermediateField.inclusion (base_le_adjoinTuple_gaussVariables Z))) f := by
      simp only [AlgHom.comp_apply]; congr 1; apply Subtype.ext
      rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]; exact hf.symm
    rw [e]; exact specializationMap_comp_inclusion_base_mem_topologicalClosure hB Z hj c ϑ hth f
  · have hi : (![Y.u] : Fin 1 → Ω) i = Y.u := by
      rw [Fin.fin_one_eq_zero i]; rfl
    rw [specializationMap_comp_inclusion_parameter_eq Z c ϑ hth f' (hf.trans hi)]
    have hv := Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.variables_mem_adjoinTuple Z 0
    rw [Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.variables_zero] at hv
    exact subset_closure hv

theorem specializationMap_mem_topologicalClosure [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hth : IsSpecializationMap Z j c ϑ) :
    ∀ f, ϑ f ∈ topologicalClosure (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
  refine Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms.adjoinTuple_algHom_mem ϑ _ (fun f f' hf => ?_) (fun i f' hf => ?_)
  · have e : ϑ f' = (ϑ.comp (IntermediateField.inclusion (adjoinTuple_parameter_le_adjoinTuple_gaussVariables Z))) f := by
      rw [AlgHom.comp_apply]; congr 1; apply Subtype.ext
      rw [IntermediateField.coe_inclusion]; exact hf.symm
    rw [e]; exact specializationMap_comp_inclusion_adjoin_mem_topologicalClosure hB Z hj c ϑ hth f
  · have e : ϑ f' = parameterAndGaussVariables Z i.succ := hth.2 i.succ f' (by rw [Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.variables_succ]; exact hf)
    rw [e]; exact subset_closure (Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.variables_mem_adjoinTuple Z i.succ)

theorem isGaussTuple_parameterValues_fieldRange [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hth : IsSpecializationMap Z j c ϑ)
    (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) ϑ.fieldRange.val (parameterValues Y (polynomialConstants Z j c)) 1 := by
  refine Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_dense (isGaussTuple_parameterValues_polynomialConstants hB Z hj c hG) fun z hz ε hε => ?_
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  have h := specializationMap_mem_topologicalClosure hB Z hj c ϑ hth f
  rw [mem_topologicalClosure_iff] at h
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 h ε hε
  exact ⟨y, hy, by rw [← dist_eq_norm]; exact hd⟩

end
end FieldRangeEnvelope
end Desingularization.SemistableReduction.EquivariantActions
