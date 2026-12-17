import Desingularization.SemistableReduction.EquivariantFamilies.PulledBackFunctionSymm
import Desingularization.SemistableReduction.StableCharts.LevelSetOfConjugates
import Desingularization.SemistableReduction.StableCharts.PushedVariableNormBounds
import Desingularization.SemistableReduction.StableCharts.FourthChartPoint
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.FirstChartHenselianFunction
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_isHenselianFunction_of_mem_firstChart [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g)
    {A : Subalgebra k Ω} (hA : ContainsPushedGenerators Y A) :
    ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g.symm (Z.Qb f) := by
  intro f hC
  let b : chartSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_localRing X.C₁ hC⟩, hC⟩
  refine ⟨pulledBackFunction hA b, ⟨_, isHenselianFunctionWithResidue_pulledBackFunction Z hA b⟩, ?_⟩
  rw [pulledBackFunction_val_eq_symm_extendedEmbedding Z g hg hA b]

theorem norm_parameterValues_le_one_of_norm_le_one (cv : Fin X.e → Ω) (hc : ∀ i, ‖cv i‖ ≤ 1) : ∀ i, ‖parameterValues Y cv i‖ ≤ 1 := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [parameterValues, Fin.append_left]
    rw [norm_tuple_apply_eq_one Y i]
  · simp only [parameterValues, Fin.append_right]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pushVariables Y i]
    · rw [norm_neg]; exact hc i

theorem norm_parameterValues_polynomialConstants_le_one (hB : LargeField k Ω) (_hG : IsGaussTuple (normValuation Ω) K.val a 1) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) : ∀ i, ‖parameterValues Y (polynomialConstants Z j c) i‖ ≤ 1 :=
  norm_parameterValues_le_one_of_norm_le_one _ fun i => norm_polynomialConstants_le_one hB.triv Z hj c i

end
end Desingularization.SemistableReduction.EquivariantActions.FirstChartHenselianFunction
