import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def DifferentialsSpannedMod (A : Subalgebra k K) (g : K) (M : Set K) : Prop :=
  ∃ (hg : g ∈ A) (hM : M ⊆ (A : Set K)), ∀ ω : Ω[(A ⧸ Ideal.span {(⟨g, hg⟩ : A)})⁄ℤ],
    ω ∈ Submodule.span (A ⧸ Ideal.span {(⟨g, hg⟩ : A)})
      (Set.range fun x : M => KaehlerDifferential.D ℤ (A ⧸ Ideal.span {(⟨g, hg⟩ : A)})
        (Ideal.Quotient.mk (Ideal.span {(⟨g, hg⟩ : A)}) ⟨x.1, hM x.2⟩))

end

section

variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

def ParametersInBoundaryIdeal {m : ℕ} (t : Fin m → k) (E : Subalgebra k K'') (f : K') : Prop :=
  ∀ R ∈ spec E, ∀ i, algebraMap k K'' (t i) ∈ spanIn R {algebraMap K' K'' f}

structure HomogeneousChartData (p : ℕ) [Fact p.Prime] (T : K'') (E : Subalgebra k K'') (r : ℕ) (f : K') where
  (s cc : ℕ)
  wt : Desingularization.LogResolution.Torification.ExponentLattice s cc →+ ℤ
  q : ℤ
  hq : q * wt (0, 0, 1) = r
  χ : Desingularization.LogResolution.Torification.ExponentLattice s cc → K''
  χ_zero : χ 0 = 1
  χ_add : ∀ a b, χ (a + b) = χ a * χ b
  χ_ne : ∀ a, χ a ≠ 0
  χ_wt : ∀ a, HasWeight (K' := K') T (wt a) (χ a)
  χ_mem : ∀ a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant s) cc, χ a ∈ E
  gen : ∀ (l : ℤ) (g : K''), g ∈ E → HasWeight (K' := K') T l g →
    g ∈ spanIn (weightZeroPart (K' := K') E) {h | ∃ a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant s) cc, wt a = l ∧ h = χ a}
  a₀ : Fin s → ℤ
  a₀_pos : ∀ i, 1 ≤ a₀ i
  f_eq : IsUnitIn E (algebraMap K' K'' f / χ (a₀, 0, 0))
  b₀ : ℤ
  α_wt : wt (a₀, 0, b₀) = 0
  f_eq0 : IsUnitIn E (algebraMap K' K'' f / χ (a₀, 0, b₀))
  m₁ : Desingularization.LogResolution.Torification.ExponentLattice s cc
  m₁_mem : m₁ ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant s) cc ∧ m₁.2.1 = 0 ∧ wt m₁ = 1
  T_eq : IsUnitIn E (T / χ m₁)
  ny2 : ℕ
  y'' : Fin ny2 → K''
  differentialsSpanned : DifferentialsSpannedMod (weightZeroPart (K' := K') E) (algebraMap K' K'' f)
    (χ '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant s) cc ∧ wt a = 0} ∪ Set.range y'')
  rank : ∀ R ∈ spec E, algebraMap K' K'' f ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R (s + cc + 1 + ny2)

def monomialChart {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)
    (g : Fin r → Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) : Subalgebra k K'' :=
  Algebra.adjoin k ((weightZeroPart (K' := K') E : Set K'') ∪ H.χ '' Desingularization.LogResolution.Torification.torificChartMonoid (positiveOrthant H.s) H.wt g)

def IsMonomialGeneratorFamily {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)
    (g : Fin r → Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) : Prop :=
  ∀ l, g l ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ H.wt (g l) = (l : ℕ)

end

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def BlowupIsLogRegularOnInvariantChart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ParametersInBoundaryIdeal t E f →
  ∀ R ∈ spec E, ∀ R'' ∈ normalizedBlowup {R} (weightIdealRangeProduct (K' := K') T r),
    IsLogRegular (principalIdeal (algebraMap K' K'' f)) R'' ∧ IsLogRegular (principalIdeal f) (comapBase (K := K') R'')

def ExistsHomogeneousChartData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ParametersInBoundaryIdeal t E f →
  ∀ R ∈ spec E, algebraMap K' K'' f ∈ nonUnitsIn R →
    ∃ s : K', algebraMap K' K'' s ∈ E ∧ IsUnitIn R (algebraMap K' K'' s) ∧
      Nonempty (HomogeneousChartData (K' := K') p T (away E (algebraMap K' K'' s)) r f)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
