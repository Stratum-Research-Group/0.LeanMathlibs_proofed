import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

structure MixedChartData {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) where
  tor : LocalPresentation k K
  isTor : IsTorusPresentation F.G tor
  r : ℕ
  X : Fin r → K
  T : K
  r₀ : ℕ
  M : ℕ
  E : ℕ
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  CA : ι → MixedCoordinates K r
  CB : ι → MixedCoordinates K r
  chart : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (A i) ∧ spec (A i) ⊆ F.X
  cover : ∀ R ∈ F.X, ∃ i, R ∈ spec (A i)
  X_eq : ∀ i, (CA i).X = X ∧ (CB i).X = X
  dimN : ∀ i, (CA i).m = M ∧ (CB i).m = M ∧ (CA i).e = E ∧ (CB i).e = E
  sep : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis k (CA i) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis k (CB i)
  etale : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart (A i) (CA i) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart (A i) (CB i)
  T_mem : ∀ i, T ∈ A i
  T_ne : T ≠ 0
  T_X : T ∈ Subfield.closure (Set.range X)
  r₀_pos : 0 < r₀
  π_eq : ∀ R ∈ F.X, T ^ r₀ ∈ F.π R ∧ F.π R ⊆ spanIn R {T ^ r₀}
  hom : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous F.G (CA i) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous F.G (CB i)
  T_hom : ∃ l, T ∈ F.G.pc l
  X_wt : ∃ (w : Fin r → Fin j → ℤ) (s : Fin r → Fin j), (∀ i, X i ∈ F.G.pc (w i)) ∧
    ∀ i i', w i (s i') = if i = i' then 1 else 0
  X_unit : ∀ R ∈ F.X, IsUnitIn R T → ∀ i, IsUnitIn R (X i)
  compatA : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), ∀ p : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (CA l) T p →
    ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (p.τ ((CA i).θ a)) ((CA i).θ a)
  compatB : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), ∀ p : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (CB l) T p →
    ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (p.τ ((CB i).θ a)) ((CB i).θ a)
  affA : ∀ i (p : LocalPresentation k K), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (CA i) T p → p.IsAdaptedToChart (A i)
  affB : ∀ i (p : LocalPresentation k K), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (CB i) T p → p.IsAdaptedToChart (A i)
  desc : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), ∀ p q : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (CA i) T p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (CB l) T q →
    ∀ a d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (q.τ (coeff d (p.τ ((CB l).θ a)))) (coeff d (p.τ ((CB l).θ a)))

def ExistsMixedPresentationChain (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (D : MixedChartData F),
  ∃ (mA mB : PresentationFamily F.X) (c : PresentationChain F F.X), c.tor = D.tor ∧ c.M = [mA, mB] ∧
    (∀ R, ∀ p ∈ mA.presentationsAt R, ∃ i, (∃ R₀ ∈ spec (D.A i), Dominates R R₀) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CA i) D.T p) ∧
    (∀ R, ∀ p ∈ mB.presentationsAt R, ∃ i, (∃ R₀ ∈ spec (D.A i), Dominates R R₀) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CB i) D.T p)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
