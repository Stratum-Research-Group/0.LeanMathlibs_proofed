import Desingularization.LogResolution.StableChartRefinement.ThetaMapConjugacy
import Desingularization.LogResolution.StableChartRefinement.GaussTupleIsometryExtension
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfConjugate
import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
import Desingularization.LogResolution.StableChartRefinement.IsometricExtension
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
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

theorem isSmall_adjoinTuple_gaussVars (Z : GaussExtension Y) : IsSmall (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) :=
  (X.isSmall.adjoinTuple _).adjoinTuple _

theorem isSmall_adjoinTuple_extendedPoint_fieldRange (Z : GaussExtension Y) : IsSmall (adjoinTuple Z.Qb.fieldRange a) :=
  ((isSmall_adjoinTuple_gaussVars Z).fieldRange Z.Qb).adjoinTuple _

theorem isOverOfGenericIsOver_of_exists_algEquiv [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hGc : IsGaussTuple (normValuation Ω) (adjoinTuple Z.Qb.fieldRange a).val Y.c 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) : IsOverOfGenericIsOver Z := by
  intro Q c hQ hgen
  obtain ⟨j, hj, hja, ho⟩ := hQ
  obtain ⟨g, hgi, hgΘ, hgb, -⟩ := hg
  set L₁ := adjoinTuple Z.Qb.fieldRange a
  have hσ : ∀ z : L₁, ‖((j : Ω →ₐ[k] Ω).comp L₁.val) z‖ = ‖(z : Ω)‖ := fun z => hj _
  have hx' := isGaussTuple_of_isConjugateOverChartPoint hB Z Q j hj hja ho c hgen
  obtain ⟨ι, hι, hιL, hιc⟩ := exists_isometry_extending_of_isGaussTuple hB (isSmall_adjoinTuple_extendedPoint_fieldRange Z) _ hσ Y.c (fun i => c i * Q.2 0) hGc hx'
  have hιF : ∀ z ∈ Z.Qb.fieldRange, ι z = j z := fun z hz =>
    hιL ⟨z, (le_sup_left : Z.Qb.fieldRange ≤ L₁) hz⟩
  have hιa : ∀ i, ι (a i) = a i := fun i => by
    rw [hιL ⟨a i, (le_sup_right : _ ≤ L₁) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)⟩]
    exact hja i
  exact isConjugateOverChartPoint_thetaMap hB Z hGaussTupleAdjoin hGQ g hgi hgΘ hgb Q j hj hja ho c (mem_closedBallSubgroup_of_isGenericParam Z Q c hgen) ι hι hιF hιa hιc

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
