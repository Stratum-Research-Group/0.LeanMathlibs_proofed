import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
abbrev ExponentLattice (r c : ℕ) : Type := (Fin r → ℤ) × (Fin c → ℤ) × ℤ
def extendedMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) : Set (ExponentLattice r c) := {x | x.1 ∈ Q ∧ ∀ j, 0 ≤ x.2.1 j}
def IsSaturated {Λ : Type} [AddCommGroup Λ] (Q : AddSubmonoid Λ) : Prop := ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def IsCharacterSystem (k : Type u) [Field k] [Algebra k K] {Λ : Type} [AddCommGroup Λ] (χ : Λ → K) {d : ℕ} (W : Fin d → K) : Prop :=
  χ 0 = 1 ∧ (∀ x y, χ (x + y) = χ x * χ y) ∧
  HasPDegree (ringExpChar K) K (Module.finrank ℤ Λ + d)
structure HomogeneousLogCoords (i : K →ₐ[k] K') (μ : K') (M : ℕ) (g : K) (R' : Subalgebra k K') where
  (r c d : ℕ)
  Q : AddSubmonoid (Fin r → ℤ)
  a₀ : Fin r → ℤ
  wt : ExponentLattice r c →+ ℤ
  q : ℤ
  m₁ : ExponentLattice r c
  χ : ExponentLattice r c → K'
  W : Fin d → K
  fg : Q.FG
  sat : IsSaturated Q
  gen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤
  a0_mem : a₀ ∈ Q
  unit : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q
  hq : q * wt (0, 0, 1) = M
  hm : m₁ ∈ extendedMonoid Q c ∧ m₁.2.1 = 0 ∧ wt m₁ = 1
  char : IsCharacterSystem k χ fun l => i (W l)
  hwt : ∀ x, HasWeight i μ (wt x) (χ x)
  mem : ∀ x ∈ extendedMonoid Q c, χ x ∈ R'
  nonU : ∀ x ∈ extendedMonoid Q c, wt x = 0 → x ≠ 0 → ¬ IsUnitIn R' (χ x)
  span : ∀ l, ∀ f ∈ R', HasWeight i μ l f → f ∈ spanIn ((R'.comap i).map i) {h | ∃ x ∈ extendedMonoid Q c, wt x = l ∧ h = χ x}
  maxl : ∀ f ∈ nonUnitsIn (R'.comap i), i f ∈ spanIn ((R'.comap i).map i) {h | ∃ x ∈ extendedMonoid Q c, wt x = 0 ∧ x ≠ 0 ∧ h = χ x}
  res : IsResiduePBasisLift (R'.comap i) W
  dim : HasPDegree (ringExpChar K) K (r + c + d)
  bdry : radicalIn R' {i g} = radicalIn R' {χ (a₀, 0, 0)}
structure IsInvariantWeightedChart (i : K →ₐ[k] K') (μ : K') (E : Subalgebra k K') (M : ℕ) (c g : K) : Prop where
  tr : Transcendental i.fieldRange μ
  top : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤
  pos : 0 < M
  chart : GlobalPresentations.IsAffineChart E
  inv : IsWeightInvariant i μ E
  unit : IsUnitIn E (μ ^ M * i c)
  g_mem : i g ∈ E
  g_ne : g ≠ 0
  mu : μ ∈ E ∧ i g ∈ radicalIn E {μ}
end
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def GoodUnderToricMap : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra k K') (M : ℕ) (c g : K), IsInvariantWeightedChart i μ E M c g → ∀ R' ∈ spec E, IsLogRegular (principalIdeal (i g)) R' →
  ∀ R'' ∈ normalizedBlowup {R'} (torificIdeal i μ M), IsLogRegular (principalIdeal (i g)) R'' ∧ IsLogRegular (principalIdeal g) (R''.comap i)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
