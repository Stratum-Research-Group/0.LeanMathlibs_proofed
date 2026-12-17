import Desingularization.SemistableReduction.EquivariantFamilies.PolynomialConstants
open IntermediateField MvPolynomial Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def topologicalClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  L.toSubfield.topologicalClosure.toIntermediateField fun c => subset_closure (L.algebraMap_mem c)

theorem mem_topologicalClosure_iff {L : IntermediateField k Ω} {x : Ω} : x ∈ topologicalClosure L ↔ x ∈ closure (L : Set Ω) :=
  Iff.rfl

theorem base_le_adjoinTuple_gaussVariables (Z : LaterGaussExtension Y) : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans le_sup_left

theorem adjoinTuple_parameter_le_adjoinTuple_gaussVariables (Z : LaterGaussExtension Y) : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  le_sup_left

theorem comp_inclusion_apply_eq_scaledSecondExtension (Z : LaterGaussExtension Y) {j : Fin Z.m} (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (hth : IsSpecializationMap Z j c ϑ) (b : chartSubring X.C₁) :
    (ϑ.comp (IntermediateField.inclusion (base_le_adjoinTuple_gaussVariables Z))) (b : K) = Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion.scaledSecondExtension Y (polynomialConstants Z j c) b := by
  rw [AlgHom.comp_apply,
    hth.1 (restrictPoint K.val (chartSubring X.C₂)) (fun _ => rfl) b (IntermediateField.inclusion (base_le_adjoinTuple_gaussVariables Z) (b : K)) rfl]
  rfl

end
end ChartExtension
end Desingularization.SemistableReduction.EquivariantActions
