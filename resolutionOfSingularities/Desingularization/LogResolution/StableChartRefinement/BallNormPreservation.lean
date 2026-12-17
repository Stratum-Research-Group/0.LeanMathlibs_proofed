import Desingularization.LogResolution.StableChartRefinement.FamilyGenericPoints
import Desingularization.LogResolution.StableChartRefinement.PointOfHenselization
import Desingularization.LogResolution.StableChartRefinement.FamilyMapsUnitBallsOfHenselization
import Desingularization.LogResolution.StableChartRefinement.FamilySolvability
import Desingularization.LogResolution.StableChartRefinement.GaussTupleGenericity
import Desingularization.LogResolution.StableChartRefinement.DiscEquivariance
import Desingularization.LogResolution.StableChartRefinement.VariablesInHenselization
import Desingularization.LogResolution.StableChartRefinement.FamilyOfDynamicsOfSolvable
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
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
namespace FamilyEquivariance

theorem preservesBallNormsFamilies_of_conjugatesDomainByAut (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hC : ConjugatesDomainByAut (X := X) (Y := Y)) : PreservesBallNormsFamilies (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  have hV0 : ∀ i, ChartDynamics.allGaussVars Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]
    exact hV Z D J R₀ A₀ hH i
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  have fixv : ∀ i, g (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ChartDynamics.allGaussVars] using hu
    · simpa [ChartDynamics.allGaussVars] using hb j
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have h := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hCompatibleAut : IsIsometricExtensionOfFamily Z t g := ⟨hi, hg, hu, hb⟩
  refine ⟨preservesBallNorms_of_mapByFamily_eq_mapByAut hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g hi true
      (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) fixv
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hCompatibleAut P hP).1),
    preservesBallNorms_of_mapByFamily_eq_mapByAut hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g.symm hi' false
      (fun f hf => symm_eq_automorphismFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hCompatibleAut P hP).2)⟩

end FamilyEquivariance

theorem preservesBallNormsFamilies (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hPointsExtend : PointsExtendToHenselization k Ω) (hHF : HenselianFunctionValuesMemHenselization k Ω) (hGS : FamilyEquivariance.AdditiveSystems.SolutionsPreserveGeneric (X := X) (Y := Y)) :
    PreservesBallNormsFamilies (X := X) (Y := Y) :=
  FamilyEquivariance.preservesBallNormsFamilies_of_conjugatesDomainByAut hP1 hLF hV (FamilyEquivariance.conjugatesDomainByAut_of_families hP1 hLF
    (FamilyEquivariance.existsFamilyOfDynamics_of_familySolvable hP1 hLF
      (FamilyEquivariance.familySolvable_of_solutionsPreserveGeneric hP1 hLF hPointsExtend hGS FamilyEquivariance.isGenericAtIdentity
        (FamilyEquivariance.disc_equivariant hP1 hLF FamilyEquivariance.isGenericAtIdentity))
      (FamilyEquivariance.familyPreservesPointsAndBalls_of_familyMapsUnitBalls (FamilyEquivariance.familyPreservesGenericPoints_of_existsPointOfHenselization hP1 hLF (FamilyEquivariance.existsPointOfHenselization hP1 hPointsExtend hHF))
      (FamilyEquivariance.familyMapsUnitBalls_of_existsPointOfHenselization (FamilyEquivariance.existsPointOfHenselization hP1 hPointsExtend hHF)))) FamilyEquivariance.isGenericAtIdentity
    (FamilyEquivariance.disc_equivariant hP1 hLF FamilyEquivariance.isGenericAtIdentity))

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
