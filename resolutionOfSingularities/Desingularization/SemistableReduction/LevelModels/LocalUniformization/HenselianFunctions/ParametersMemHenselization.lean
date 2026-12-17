import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinementOfMonomialNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def ParametersMemHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ i, BallDynamics.allVars Z i ∈ localHenselization (normValuation Ω) R₀.R

def FamilyPreservesBallNorms : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →
  (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinParams K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

def MonomialBoundsOfTorusAutomorphisms : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →
  (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R →
  ∀ g, IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

theorem preservesMonomialNormsOfFamilyAutomorphisms_of_ballNorms (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : ParametersMemHenselization (X := X) (Y := Y)) (hB : FamilyPreservesBallNorms (X := X) (Y := Y)) :
    PreservesMonomialNormsOfFamilyAutomorphisms (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS t ht g hi hg hu hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  have hVS : ∀ i, BallDynamics.allVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]; exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_parameterFamily Z R₀ A₀ S hS hA₀ hC2 hVS t g hi hg hu hb
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  exact ⟨preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem preservesMonomialNormsOfTorusAutomorphisms_of_bounds (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : ParametersMemHenselization (X := X) (Y := Y)) (hB : MonomialBoundsOfTorusAutomorphisms (X := X) (Y := Y)) :
    PreservesMonomialNormsOfTorusAutomorphisms (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, -, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  have hVS : ∀ i, BallDynamics.allVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]; exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_torusAction Z R₀ A₀ S hS hA₀ hC2 hGa hVS g hg
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  exact ⟨preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, preservesMonomialNorms_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem existsStableToricRefinement_of_parametersMemHenselization (hToricRefinementEventuallyStable : ExistsToricRefinementEventuallyStable k Ω (normValuation Ω)) (hStabilityProperties : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : ParametersMemHenselization (X := X) (Y := Y)) (hFamilyPreservesBallNorms : FamilyPreservesBallNorms (X := X) (Y := Y))
    (hBT : MonomialBoundsOfTorusAutomorphisms (X := X) (Y := Y)) : BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y) :=
  existsStableToricRefinement_of_preservesMonomialNorms hToricRefinementEventuallyStable hStabilityProperties hP1 hLF (preservesMonomialNormsOfFamilyAutomorphisms_of_ballNorms hLF hV hFamilyPreservesBallNorms) (preservesMonomialNormsOfTorusAutomorphisms_of_bounds hLF hV hBT)

end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
