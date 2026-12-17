import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

structure HomogeneousCoordinates (p : ℕ) (T : K'') (E : Subalgebra k K'') (r : ℕ) (f : K') where
  (s cc w : ℕ)
  w_pos : 0 < w
  w_dvd : (w : ℤ) ∣ (r : ℤ)
  ν : K''
  ν_wt : HasWeight (K' := K') T w ν
  ν_unit : IsUnitIn E ν
  x : Fin s → K''
  y : Fin cc → K''
  dx : Fin s → ℤ
  yWeight : Fin cc → ℤ
  x_wt : ∀ i, HasWeight (K' := K') T (dx i) (x i)
  y_wt : ∀ j, HasWeight (K' := K') T (yWeight j) (y j)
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
  rank : ((s + cc + 1 : ℕ) : Cardinal.{u}) = Algebra.trdeg k K'' + 1
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
