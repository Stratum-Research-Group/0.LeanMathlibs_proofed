import Desingularization.LogResolution.StableChartRefinement.ValueFieldMembership
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_of_isConjugateOverChartPoint (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (Q : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hja : ∀ i, j (a i) = a i) (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) Q) (c : Fin X.e → Ω)
    (hgen : IsGenericParam Z Q c) :
    IsGaussTuple (normValuation Ω) ((j : Ω →ₐ[k] Ω).comp (adjoinTuple Z.Qb.fieldRange a).val) (fun i => c i * Q.2 0) 1 :=
  ValueField.isGaussTuple_of_norm_coeff_le _ _ (ValueField.valueRing Z Q) (ValueField.norm_coeff_le_norm_eval_mul Z Q c hgen) hgen.2.1 (ValueField.mem_valueField_of_liesOver Z Q j ho)

theorem isGaussTuple_of_isConjugateOfIdentity (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (P : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hja : ∀ i, j (a i) = a i) (hP1 : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f = j f) (hP2 : ∀ i, P.2 i = j (allGaussVars Z i))
    (s : Fin X.e → Ω) (hgen : IsGenericParam Z P s) :
    IsGaussTuple (normValuation Ω) ((j : Ω →ₐ[k] Ω).comp (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val) (fun i => s i * P.2 0) 1 :=
  ValueField.isGaussTuple_of_norm_coeff_le _ _ (ValueField.valueRing Z P) (ValueField.norm_coeff_le_norm_eval_mul Z P s hgen) hgen.2.1 (ValueField.mem_valueField_of_isConjugateOfIdentity Z P j hP1 hP2)

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
