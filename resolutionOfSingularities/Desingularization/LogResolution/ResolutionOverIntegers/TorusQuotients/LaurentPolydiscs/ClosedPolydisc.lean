import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def sectionToField {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) (s : c.S) : K' :=
  algebraMap K K' ((c.σ s : c.A) : K)

variable [Algebra k (WittVector p O)]

structure PolydiscData (V : PerfectCompleteValuation p O) (F₀ : EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (P : UntiltPoint V k K') where
  c : BoundaryZariskiChart p F₀.π F₀.X
  j : c.S →+* WittVector p O
  τ : Fin c.n → O
  lift : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ
  J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)
  powerSeriesExt_compatible : IsPowerSeriesExtension c.C j J
  h : MvPowerSeries (Fin c.n) (WittVector p O)
  phi : J (c.C.equation p) = distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) h
  vb : Fin l → O
  tilt : ∀ i, IsTiltOfValue P (X'.v i) (vb i)
  vne : ∀ i, P.seminorm (X'.v i) ≠ 0
  ρ : O
  ρval : V.v ρ = V.v (∏ i, τ i ^ c.C.α i) ^ N
  E : Finset K'
  mono : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ
  chart : IsNormalAffineChart (toricChart c.A (E : Set K'))
  inv : X'.F.G.IsHomogeneous (toricChart c.A (E : Set K'))
  f : K'
  fT : f ∈ toricChart c.A (E : Set K')
  fhom : ∃ d, f ∈ X'.F.G.pc d
  fP : P.seminorm f = 1
  spec_le : ∀ R ∈ spec (toricChart c.A (E : Set K')), IsUnitIn R f → R ∈ X'.F.X
  cen : ∀ Q : UntiltPoint V k K', IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, IsCenterOf Q R →
    R ∈ spec (toricChart c.A (E : Set K'))

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
