import Desingularization.LogResolution.StableChartRefinement.PointCompAutomorphism
import Desingularization.LogResolution.StableChartRefinement.SecondChartRingHom
import Desingularization.LogResolution.StableChartRefinement.PointMapIsometryInvariance
import Desingularization.LogResolution.StableChartRefinement.GaussTupleUpdate
import Desingularization.LogResolution.StableChartRefinement.IsometricExtensionOfAdjoinTuple
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def AutomorphismAndInversePreserveGaussNorm (Y : PushedValuation X) : Prop := ∀ (t : Fin n) (b : Bool) (S : Subalgebra k Ω),
  (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) → ∀ π, IsPointOfImage Y S π → ∀ (q : MvPolynomial (Fin N) K),
    (∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) → ∀ f' : S,
    (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) (eval₂ (K.val : K →+* Ω) a q) →
    ‖π f'‖ = ‖eval₂ (imageOnBase Y : K →+* Ω) a q‖

theorem automorphismPreservesGaussNorm_of_automorphismAndInverse {Y : PushedValuation X} (h : AutomorphismAndInversePreserveGaussNorm Y) : AutomorphismPreservesGaussNorm Y :=
  fun t S hS π hπ q hq f' hf => h t true S hS π hπ q hq f' (by simpa using hf)

namespace GenericSolutions

noncomputable def normalizedParameter (Y : PushedValuation X) : Fin X.e → Ω := fun i => Y.s' i / Y.u

theorem centerSubalgebraAdjoin_firstChart_le_adjoinTuple (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₁ a ≤ (adjoinTuple K a).toSubalgebra :=
  ChartDynamics.GaussStableDynamics.centerSubalgebraAdjoin_firstChart_le_secondChart.trans (centerSubalgebraAdjoin_le_adjoinTuple X)

def ImageEqTransitionAtBasePoint (Y : PushedValuation X) : Prop := ∀ (b : centerSubring X.C₁) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
  X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * normalizedParameter Y i) b = Y.Q f

def ExtendsOfClose (X : ChartTower p K a FF ℓA) : Prop := ∀ P : adjoinTuple K a →ₐ[k] Ω, (∀ x, ‖P x‖ = ‖(x : Ω)‖) →
  ∀ W : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω, X.Close (P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X))) W →
  ∃ P₁ : adjoinTuple K a →ₐ[k] Ω, (∀ f : centerSubalgebraSupAdjoin X.C₁ a, P₁ ⟨f, centerSubalgebraAdjoin_firstChart_le_adjoinTuple X f.2⟩ = W f) ∧
    ∀ x : adjoinTuple K a, x ≠ 0 → ‖P₁ x - P x‖ < ‖P x‖

def ExistsGenericSolution (Y : PushedValuation X) : Prop := ∀ t, ∃ s : Fin X.e → Ω, (∀ l, additiveSystemValue p (X.ψ t l) id s (normalizedParameter Y) = 0) ∧
  (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ IsGaussTuple (normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) s (fun _ => Y.ru⁻¹)

def ExistsGenericInverseSolution (Y : PushedValuation X) : Prop := ∀ t, ∃ σ : Fin X.e → Ω,
  (∀ l, additiveSystemValue p (X.ψ t l) (fun z => (FF t).g.symm z) (normalizedParameter Y) σ = 0) ∧ (∀ i, ‖σ i‖₊ ≤ X.ρ) ∧
  IsGaussTuple (normValuation Ω) (((FF t).g.symm : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) σ (fun _ => Y.ru⁻¹)

end GenericSolutions
end
end Desingularization.LogResolution.PushedBall.PushedFamilies
