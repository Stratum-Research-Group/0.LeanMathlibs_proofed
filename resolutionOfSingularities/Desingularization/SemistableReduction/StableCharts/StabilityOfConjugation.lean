import Desingularization.SemistableReduction.StableCharts.FiberPreservationOfSecondChartPoint
import Desingularization.SemistableReduction.StableCharts.SecondChartPointExistence
import Desingularization.SemistableReduction.StableCharts.UnitBallPreservation
import Desingularization.SemistableReduction.StableCharts.FamilySolvesOfGenericity
import Desingularization.SemistableReduction.StableCharts.GenericAtIdentity
import Desingularization.SemistableReduction.StableCharts.EquivariantAtIdentity
import Desingularization.SemistableReduction.StableCharts.BallNormTransferFamilies
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}
namespace ConjugationFamilies

theorem stability_of_conjugation (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hC : FamilyConjugation (X := X) (Y := Y)) : BallNormTransferFamilies (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  have hV0 : ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]
    exact hV Z D J R₀ A₀ hH i
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_localRing X.C₁
  have fixv : ∀ i, g (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [TowerExtensions.parameterAndGaussVariables] using hu
    · simpa [TowerExtensions.parameterAndGaussVariables] using hb j
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have h := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hCompatibleAut : IsCompatibleAutomorphism Z t g := ⟨hi, hg, hu, hb⟩
  refine ⟨ballNormTransfer_of_familyPoint_eq_autPoint hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g hi true
      (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) fixv
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hCompatibleAut P hP).1),
    ballNormTransfer_of_familyPoint_eq_autPoint hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g.symm hi' false
      (fun f hf => symm_eq_isometricFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hCompatibleAut P hP).2)⟩

end ConjugationFamilies

theorem stability_of_genericSolution (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hPointsExtend : PointsExtendToHenselization k Ω) (hHF : HenselianValuesMemHenselization k Ω) (hGS : ConjugationFamilies.AdditiveSystems.GenericityOfSolutions (X := X) (Y := Y)) :
    BallNormTransferFamilies (X := X) (Y := Y) :=
  ConjugationFamilies.stability_of_conjugation hP1 hLF hV (ConjugationFamilies.familyConjugation_of_familyExists hP1 hLF
    (ConjugationFamilies.familyExists_of_familySolves hP1 hLF
      (ConjugationFamilies.familySolves_of_genericityOfSolutions hP1 hLF hPointsExtend hGS ConjugationFamilies.isGenericAtIdentity
        (ConjugationFamilies.isEquivariantAtIdentity_of_isGenericAtIdentity hP1 hLF ConjugationFamilies.isGenericAtIdentity))
      (ConjugationFamilies.familyPreservesFiberBalls_of_familyPreservesFiber (ConjugationFamilies.familyPreservesFiber_of_existsSecondChartPoint hP1 hLF (ConjugationFamilies.existsSecondChartPoint hP1 hPointsExtend hHF))
      (ConjugationFamilies.familyPreservesUnitBalls_of_existsSecondChartPoint (ConjugationFamilies.existsSecondChartPoint hP1 hPointsExtend hHF)))) ConjugationFamilies.isGenericAtIdentity
    (ConjugationFamilies.isEquivariantAtIdentity_of_isGenericAtIdentity hP1 hLF ConjugationFamilies.isGenericAtIdentity))

end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
