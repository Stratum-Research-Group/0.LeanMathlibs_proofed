import Desingularization.SemistableReduction.StableCharts.ParametersInFieldRange
import Desingularization.SemistableReduction.StableCharts.GaussTupleIsometry
import Desingularization.SemistableReduction.StableCharts.GaussTupleOfConjugate
import Desingularization.SemistableReduction.StableCharts.TorusFamilies
import Desingularization.SemistableReduction.StableCharts.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleTranscendenceDegree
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

theorem trdeg_adjoinTuple_gaussVariables_finite (Z : LaterGaussExtension Y) : Algebra.trdeg k (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) < Cardinal.aleph0 :=
  ChartCast.trdeg_adjoinTuple_lt_alephZero (ChartCast.trdeg_adjoinTuple_lt_alephZero (DominatingCharts.trdeg_finite_of_chart X.C₁) _) _

theorem trdeg_adjoinTuple_extendedEmbedding_finite (Z : LaterGaussExtension Y) : Algebra.trdeg k (adjoinTuple Z.Qb.fieldRange a) < Cardinal.aleph0 :=
  ChartCast.trdeg_adjoinTuple_lt_alephZero (by rw [JacobianBound.trdeg_fieldRange]; exact trdeg_adjoinTuple_gaussVariables_finite Z) _

theorem genShiftPreservesOverFirst_of_exists_isometry [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hGc : IsGaussTuple (normValuation Ω) (adjoinTuple Z.Qb.fieldRange a).val Y.c 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) : GenShiftPreservesOverFirst Z := by
  intro Q c hQ hgen
  obtain ⟨j, hj, hja, ho⟩ := hQ
  obtain ⟨g, hgi, hgΘ, hgb, -⟩ := hg
  set L₁ := adjoinTuple Z.Qb.fieldRange a
  have hσ : ∀ z : L₁, ‖((j : Ω →ₐ[k] Ω).comp L₁.val) z‖ = ‖(z : Ω)‖ := fun z => hj _
  have hx' := isGaussTuple_mul_of_isGenericParameter hB Z Q j hj hja ho c hgen
  obtain ⟨ι, hι, hιL, hιc⟩ := exists_isometry_extend_of_isGaussTuple hB (trdeg_adjoinTuple_extendedEmbedding_finite Z) _ hσ Y.c (fun i => c i * Q.2 0) hGc hx'
  have hιF : ∀ z ∈ Z.Qb.fieldRange, ι z = j z := fun z hz =>
    hιL ⟨z, (le_sup_left : Z.Qb.fieldRange ≤ L₁) hz⟩
  have hιa : ∀ i, ι (a i) = a i := fun i => by
    rw [hιL ⟨a i, (le_sup_right : _ ≤ L₁) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)⟩]
    exact hja i
  exact isConjugateOfIdentity_actParameter hB Z hGaussTupleAdjoin hGQ g hgi hgΘ hgb Q j hj hja ho c (mem_normBall_of_isGenericParameter Z Q c hgen) ι hι hιF hιa hιc

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
