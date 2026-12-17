import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParametersMemHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementOfGaussHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding FamilyPreservesBallNorms MonomialBoundsOfTorusAutomorphisms PreservesMonomialNormsOfFamilyAutomorphisms PreservesMonomialNormsOfTorusAutomorphisms StabilityHypotheses ParametersMemHenselization existsStableToricRefinement_of_preservesMonomialNorms existsStableToricRefinement_of_parametersMemHenselization preservesMonomialNormsOfFamilyAutomorphisms_of_ballNorms preservesMonomialNormsOfTorusAutomorphisms_of_bounds
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def VarsMemHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ i, BallDynamics.allVars Z i ∈ localHenselization (normValuation Ω) R₀.R

def FamilyAutomorphismBallForm : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →
  (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinParams K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

def TorusAutomorphismBallForm : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →
  (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R →
  ∀ g, IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

theorem familyAutomorphismGaussHypothesis_of_ballForm (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : FamilyAutomorphismBallForm (X := X) (Y := Y)) :
    FamilyAutomorphismGaussHypothesis (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS t ht g hi hg hu hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  have hVS : ∀ i, BallDynamics.allVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]
    exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_parameterFamily Z R₀ A₀ S hS hA₀ hC2 hVS t g hi hg hu hb
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  exact ⟨preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem torusAutomorphismGaussHypothesis_of_ballForm (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : TorusAutomorphismBallForm (X := X) (Y := Y)) :
    TorusAutomorphismGaussHypothesis (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, -, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  have hVS : ∀ i, BallDynamics.allVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]
    exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_torusAction Z R₀ A₀ S hS hA₀ hC2 hGa hVS g hg
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  exact ⟨preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem existsToricRefinementStable_of_ballForms_of_vars (hToricRefinementEventuallyStable : ExistsToricRefinementEventuallyStable k Ω (normValuation Ω)) (hStabilityProperties : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hFamilyAutomorphismBallForm : FamilyAutomorphismBallForm (X := X) (Y := Y))
    (hBT : TorusAutomorphismBallForm (X := X) (Y := Y)) : BackwardStability.ExistsToricRefinementStable (X := X) (Y := Y) :=
  existsToricRefinementStable_of_gaussHypotheses hToricRefinementEventuallyStable hStabilityProperties hP1 hLF (familyAutomorphismGaussHypothesis_of_ballForm hLF hV hFamilyAutomorphismBallForm) (torusAutomorphismGaussHypothesis_of_ballForm hLF hV hBT)

end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
