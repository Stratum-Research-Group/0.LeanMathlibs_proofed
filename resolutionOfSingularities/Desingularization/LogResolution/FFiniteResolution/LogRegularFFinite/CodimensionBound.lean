import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def powMulSet (A : Subalgebra k K) (T : K) (n : ℕ) : Set K := {x | ∃ a ∈ A, x = T ^ n * a}

def PresentationMovesConstantsByRadius (p : LocalPresentation k K) (A : Subalgebra k K) : Prop :=
  ∀ (x : k) (β : Fin p.N →₀ ℕ), coeff β (p.τ (algebraMap k K x) - C (algebraMap k K x)) ∈ powMulSet A p.T 1

def ChainMovesConstantsByRadius {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) : Prop :=
  (∀ x : k, c.tor.τ (algebraMap k K x) = C (algebraMap k K x)) ∧ ∀ m ∈ c.M, ∀ i, PresentationMovesConstantsByRadius (m.p i) (m.A i)

def NoUnitRadius {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (z : Subalgebra k K) : Prop :=
  ∀ m ∈ c.M, ∀ q ∈ m.presentationsAt z, ¬ IsUnitIn z q.T

end

variable (k : Type u) [Field k]

def CodimensionBoundPredicate.HasCodimBound (A : LocalizedFrame k) (m : ℕ) : Prop :=
  ∀ w ∈ A.F.tube A.space, (∀ z ∈ A.space, w.HasCenterOn z → NoUnitRadius A.c z) → A.c.HasCodimLE A.F.X w m

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
