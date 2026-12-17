import Desingularization.LogResolution.PresentationChains.PresentationFamilies
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure MixedCoordinates (K : Type u) (r : ℕ) where
  m : ℕ
  e : ℕ
  X : Fin r → K
  θ : Fin m → K
  ω : Fin e → K

def MixedCoordinates.coords {r : ℕ} (C : MixedCoordinates K r) : Fin r ⊕ Fin C.m ⊕ Fin C.e → K :=
  Sum.elim C.X (Sum.elim C.θ C.ω)

def IsSeparatingTranscendenceBasis (k : Type u) [Field k] [Algebra k K] {r : ℕ} (C : MixedCoordinates K r) : Prop :=
  AlgebraicIndependent k C.coords ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range C.coords)) K

def IsEtaleOverCoordinates {r : ℕ} (A : Subalgebra k K) (C : MixedCoordinates K r) : Prop :=
  ∃ h : Algebra.adjoin k (Set.range C.coords) ≤ A,
    (Subalgebra.inclusion h).toRingHom.FormallyUnramified ∧ (Subalgebra.inclusion h).toRingHom.FiniteType

def IsHomogeneousCoordinates {j r : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (C : MixedCoordinates K r) : Prop := ∀ a, ∃ l, C.coords a ∈ G.pc l

def IsMixedPresentation {r : ℕ} (C : MixedCoordinates K r) (T : K) (p : Presentation k K) : Prop :=
  p.T = T ∧ (∀ i, p.ε i = false) ∧ ∃ e : Fin C.m ⊕ Fin C.e ≃ Fin p.N,
    (∀ i, p.τ (C.X i) = MvPowerSeries.C (C.X i)) ∧
    (∀ a, p.τ (C.θ a) = MvPowerSeries.C (C.θ a) + MvPowerSeries.C T * MvPowerSeries.X (e (Sum.inl a))) ∧
    (∀ b, p.τ (C.ω b) = MvPowerSeries.C (C.ω b) + MvPowerSeries.X (e (Sum.inr b)))

def SeriesCongrMod {σ : Type} (R : Subalgebra k K) (T : K) (F : MvPowerSeries σ K) (f : K) : Prop :=
  ∀ d, coeff d (F - MvPowerSeries.C f) ∈ Desingularization.LogRegularModels.spanIn R {T}

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
