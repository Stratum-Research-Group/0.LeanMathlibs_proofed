import Desingularization.SemistableReduction.StableCharts.LocalHenselizationMembership
import Desingularization.SemistableReduction.StableCharts.StableToricRefinementOfMonomialNormBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def VarsMemHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ localHenselization (normValuation Ω) R₀.R

def BallNormTransferFamilies : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra k Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → BallNormTransfer R₀ A₀ S S₀ g ∧ BallNormTransfer R₀ A₀ S S₀ g.symm

def BallNormTransferTori : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra k Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R →
  ∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → BallNormTransfer R₀ A₀ S S₀ g ∧ BallNormTransfer R₀ A₀ S S₀ g.symm

theorem monomialNormBoundFamilies_of_ballNormTransferFamilies (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : BallNormTransferFamilies (X := X) (Y := Y)) :
    MonomialNormBoundFamilies (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS t ht g hi hg hu hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  have hVS : ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]
    exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_localHenselization_of_isometricFamily Z R₀ A₀ S hS hA₀ hC2 hVS t g hi hg hu hb
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  exact ⟨monomialNormBound_of_ballNormTransfer R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, monomialNormBound_of_ballNormTransfer R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem monomialNormBoundTori_of_ballNormTransferTori (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : BallNormTransferTori (X := X) (Y := Y)) :
    MonomialNormBoundTori (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, -, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  have hVS : ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]
    exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_localHenselization_of_isTorusAction Z R₀ A₀ S hS hA₀ hC2 hGa hVS g hg
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  exact ⟨monomialNormBound_of_ballNormTransfer R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, monomialNormBound_of_ballNormTransfer R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem existsStableToricRefinement_of_ballNormTransfer (hStableToricRefinementOfBallBound : ExistsStableToricRefinementOfBallBound k Ω (normValuation Ω)) (hStabilityCriteriaHold : StabilityCriteriaHold k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hBallNormTransferFamilies : BallNormTransferFamilies (X := X) (Y := Y))
    (hBT : BallNormTransferTori (X := X) (Y := Y)) : TowerExtensions.ExistsStableToricRefinement (X := X) (Y := Y) :=
  existsStableToricRefinement_of_monomialNormBound hStableToricRefinementOfBallBound hStabilityCriteriaHold hP1 hLF (monomialNormBoundFamilies_of_ballNormTransferFamilies hLF hV hBallNormTransferFamilies) (monomialNormBoundTori_of_ballNormTransferTori hLF hV hBT)

end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
