import Desingularization.SemistableReduction.StableCharts.ValueFieldConjugates
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isGaussTuple_mul_of_isGenericParameter (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (Q : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hja : ∀ i, j (a i) = a i) (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) Q) (c : Fin X.e → Ω)
    (hgen : IsGenericParameter Z Q c) :
    IsGaussTuple (normValuation Ω) ((j : Ω →ₐ[k] Ω).comp (adjoinTuple Z.Qb.fieldRange a).val) (fun i => c i * Q.2 0) 1 :=
  ValueRingClosure.isGaussTuple_of_norm_coeff_le _ _ (ValueRingClosure.valueRing Z Q) (ValueRingClosure.norm_coeff_le_norm_eval_of_isGenericParameter Z Q c hgen) hgen.2.1 (ValueRingClosure.map_mem_valueField_of_liesOver Z Q j ho)

theorem isGaussTuple_of_isConjugateOfIdentity (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (P : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hja : ∀ i, j (a i) = a i) (hP1 : ∀ f : productChartRing X.C₁ a, P.1 f = j f) (hP2 : ∀ i, P.2 i = j (parameterAndGaussVariables Z i))
    (s : Fin X.e → Ω) (hgen : IsGenericParameter Z P s) :
    IsGaussTuple (normValuation Ω) ((j : Ω →ₐ[k] Ω).comp (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val) (fun i => s i * P.2 0) 1 :=
  ValueRingClosure.isGaussTuple_of_norm_coeff_le _ _ (ValueRingClosure.valueRing Z P) (ValueRingClosure.norm_coeff_le_norm_eval_of_isGenericParameter Z P s hgen) hgen.2.1 (ValueRingClosure.mem_valueField_of_isConjugateOfIdentity Z P j hP1 hP2)

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
