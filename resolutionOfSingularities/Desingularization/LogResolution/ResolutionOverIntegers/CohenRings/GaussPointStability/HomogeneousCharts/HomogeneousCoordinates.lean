import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.BlowupMonomialChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

structure HomogeneousCoordinates (p ee : ℕ) [Fact p.Prime] (T : K'') (E : Subalgebra k K'') (r : ℕ) (f : K') where
  (s cc w : ℕ)
  w_pos : 0 < w
  w_dvd : (w : ℤ) ∣ (r : ℤ)
  ν : K''
  ν_wt : HasWeight (K' := K') T w ν
  ν_unit : IsUnitIn E ν
  x : Fin s → K''
  y : Fin cc → K''
  dx : Fin s → ℤ
  freeCoordWeight : Fin cc → ℤ
  x_wt : ∀ i, HasWeight (K' := K') T (dx i) (x i)
  y_wt : ∀ j, HasWeight (K' := K') T (freeCoordWeight j) (y j)
  x_mem : ∀ i, x i ∈ E ∧ x i ≠ 0
  y_mem : ∀ j, y j ∈ E ∧ y j ≠ 0
  mm_ne : (1 : K'') ∉ spanIn E (Set.range x ∪ Set.range y)
  res : ∀ (l : ℤ) (h : K''), h ∈ E → HasWeight (K' := K') T l h →
    ∃ a ∈ weightZeroPart (K' := K') E, h - a * ν ^ (l / (w : ℤ)) ∈ spanIn E (Set.range x ∪ Set.range y) ∧
      (¬ (w : ℤ) ∣ l → a = 0)
  max0 : ∀ a ∈ weightZeroPart (K' := K') E, a ∉ spanIn E (Set.range x ∪ Set.range y) →
    ∃ b ∈ weightZeroPart (K' := K') E, a * b - 1 ∈ spanIn E (Set.range x ∪ Set.range y)
  a₀ : Fin s → ℤ
  a₀_pos : ∀ i, 1 ≤ a₀ i
  b₀ : ℤ
  f_eq : IsUnitIn E (algebraMap K' K'' f / ((∏ i, x i ^ a₀ i) * ν ^ b₀))
  b₁ : Fin s → ℤ
  b₁_nn : ∀ i, 0 ≤ b₁ i
  c₁ : ℤ
  T_eq : IsUnitIn E (T / ((∏ i, x i ^ b₁ i) * ν ^ c₁))
  rank : ∀ R ∈ spec E, algebraMap K' K'' f ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R (s + cc + 1 + ee)
end

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def WeightZeroIsUnitOffCoordinateSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ParametersInBoundaryIdeal t E f →
  ∀ R ∈ spec E, algebraMap K' K'' f ∈ nonUnitsIn R →
    ∃ s : K', algebraMap K' K'' s ∈ E ∧ IsUnitIn R (algebraMap K' K'' s) ∧
      ∃ H0 : HomogeneousCoordinates (K' := K') p ee T (away E (algebraMap K' K'' s)) r f,
        ∀ a ∈ weightZeroPart (K' := K') (away E (algebraMap K' K'' s)),
          a ∉ spanIn (away E (algebraMap K' K'' s)) (Set.range H0.x ∪ Set.range H0.y) → IsUnitIn R a

def MonomialChartIsLogRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ParametersInBoundaryIdeal t E f → ∀ H : HomogeneousChartData (K' := K') p T E r f, ∀ g, IsMonomialGeneratorFamily H g →
  ∀ R'' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (monomialChart H g)), algebraMap K' K'' f ∈ nonUnitsIn R'' →
    IsLogRegular (principalIdeal (algebraMap K' K'' f)) R''

def MonomialChartTraceIsLogRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ParametersInBoundaryIdeal t E f → ∀ H : HomogeneousChartData (K' := K') p T E r f, ∀ g, IsMonomialGeneratorFamily H g →
  ∀ R'' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (monomialChart H g)), algebraMap K' K'' f ∈ nonUnitsIn R'' →
    IsLogRegular (principalIdeal f) (comapBase (K := K') R'')

def IsLogRegularAtUnitLocus : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f →
  ∀ R ∈ spec E, ∀ R'' ∈ normalizedBlowup {R} (weightIdealRangeProduct (K' := K') T r), IsUnitIn R'' (algebraMap K' K'' f) →
    IsLogRegular (principalIdeal (algebraMap K' K'' f)) R'' ∧ IsLogRegular (principalIdeal f) (comapBase (K := K') R'')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
