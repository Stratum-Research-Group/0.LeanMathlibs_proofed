import Desingularization.LogResolution.StableChartRefinement.LocalHenselization
import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfNormBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def VarsMemHenselization : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ i, ChartDynamics.allGaussVars Z i ∈ localHenselization κg (normValuation Ω) R₀.R

def PreservesBallNormsFamilies : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  (S₀ : Set Ω) = localHenselization κg (normValuation Ω) R₀.R →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

def PreservesBallNormsTori : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  (S₀ : Set Ω) = localHenselization κg (normValuation Ω) R₀.R →
  ∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

theorem monomialNormBoundFamilies_of_preservesBallNorms (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : PreservesBallNormsFamilies (X := X) (Y := Y)) :
    MonomialNormBoundFamilies (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS t ht g hi hg hu hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBI, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF κg _ R₀ hBI.1
  have hVS : ∀ i, ChartDynamics.allGaussVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]; exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_automorphismFamily Z R₀ A₀ S hS hA₀ hC2 hVS t g hi hg hu hb
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  exact ⟨monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem monomialNormBoundTori_of_preservesBallNorms (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : PreservesBallNormsTori (X := X) (Y := Y)) :
    MonomialNormBoundTori (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, hBI, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF κg _ R₀ hBI.1
  have hVS : ∀ i, ChartDynamics.allGaussVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]; exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_isTorusAction Z R₀ A₀ S hS hA₀ hC2 hGa hVS g hg
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  exact ⟨monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem stableToricRefinementExists_of_varsMemHenselization (hStableToricRefinementOfBallBound : ExistsStableRefinementOfFull k Ω (normValuation Ω)) (hStabilityCriteriaHold : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hBallNormTransferFamilies : PreservesBallNormsFamilies (X := X) (Y := Y))
    (hBT : PreservesBallNormsTori (X := X) (Y := Y)) : ChartDynamics.StableToricRefinementExists (X := X) (Y := Y) :=
  stableToricRefinementExists_of_monomialNormBound hStableToricRefinementOfBallBound hStabilityCriteriaHold hP1 hLF (monomialNormBoundFamilies_of_preservesBallNorms hLF hV hBallNormTransferFamilies) (monomialNormBoundTori_of_preservesBallNorms hLF hV hBT)

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
