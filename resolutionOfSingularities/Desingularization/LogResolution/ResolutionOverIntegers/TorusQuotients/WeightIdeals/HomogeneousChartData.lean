import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.TorusFamilies.TorificationLatticeSplitting
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

def HasWeight (T : K'') (l : ℤ) (f : K'') : Prop := ∃ g : K', f = algebraMap K' K'' g * T ^ l

def IsWeightInvariant (T : K'') (A : Subalgebra k K'') : Prop :=
  ∀ f ∈ A, f ∈ Submodule.span k {g | g ∈ A ∧ ∃ l, HasWeight (K' := K') T l g}

def weightIdeal (T : K'') (l : ℤ) : IdealSheaf k K'' := fun R => spanIn R {f | f ∈ R ∧ HasWeight (K' := K') T l f}

def weightIdealRangeProduct (T : K'') (r : ℕ) : IdealSheaf k K'' :=
  (List.range r).foldr (fun l J => idealMul (weightIdeal (K' := K') T l) J) (fun R => spanIn R {1})

def weightZeroPart (A : Subalgebra k K'') : Subalgebra k K'' := mapToExtensionField (K' := K'') (comapBase (K := K') A)
end

def principalIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] (f : K) : IdealSheaf k K := fun R => spanIn R {f}

def positiveOrthant (s : ℕ) : AddSubmonoid (Fin s → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' := fun ha hb i => by simp only [Pi.add_apply]; exact add_nonneg (ha i) (hb i)
  zero_mem' := fun _ => le_refl 0

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

structure InvariantChartSetting (p : ℕ) (T : K'') (E : Subalgebra k K'') (r : ℕ) (c f : K') : Prop where
  tr : Transcendental K' T
  top : IntermediateField.adjoin K' {T} = ⊤
  pos : 0 < r
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E
  inv : IsWeightInvariant (K' := K') T E
  unit : IsUnitIn E (algebraMap K' K'' c * T ^ r)
  f_mem : algebraMap K' K'' f ∈ E
  f_ne : f ≠ 0
  T_mem : T ∈ E
  T_div : ∀ R ∈ spec E, ∃ N : ℕ, (algebraMap K' K'' f) ^ N ∈ spanIn R {T}
  p_mem : ∀ R ∈ spec E, (p : K'') ∈ spanIn R {algebraMap K' K'' f}
  snc : ∀ R ∈ spec E, IsSncAt (principalIdeal (algebraMap K' K'' f)) R

structure HomogeneousChartData (p : ℕ) (T : K'') (E : Subalgebra k K'') (r : ℕ) (f : K') where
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
  formallyUnramified_weightZero : ∃ h : Algebra.adjoin k (χ '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant s) cc ∧ wt a = 0}) ≤ weightZeroPart (K' := K') E,
    (Subalgebra.inclusion h).toRingHom.FormallyUnramified
  rank : ((s + cc + 1 : ℕ) : Cardinal.{u}) = Algebra.trdeg k K'' + 1
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
