import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.MaxNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPair (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {m : ℕ} (t : Fin m → Λ) (jj : ℕ) where
  F : EquivariantBoundaryVariety Λ K jj
  Fb : EquivariantBoundaryVariety kb Kb jj
  ch : Set (DoubleChart (p := p) Λ K kb Kb)
  snc : ∀ R ∈ F.X, IsSncAt (pullback F.X F.π) R
  sncb : ∀ R ∈ Fb.X, IsSncAt (pullback Fb.X Fb.π) R
  chR : ∀ D ∈ ch, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R ∧ spec D.R ⊆ F.X ∧
    ∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.ι (∏ i, D.C.coord i ^ D.C.α i) : D.R) : K)}
  chRb : ∀ D ∈ ch, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb ∧ spec D.Rb ⊆ Fb.X ∧
    ∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.ιb (∏ i, D.C.coord i ^ D.C.α i) : D.Rb) : Kb)}
  cov : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ D ∈ ch, R ∈ spec D.R
  covb : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∃ D ∈ ch, R ∈ spec D.Rb
  indep : ∀ D ∈ ch, ∀ D' ∈ ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb), D.PointsCorrespond V P τP →
    (∃ j, D'.IsChartLift V P j) → (∃ τ, D'.IsChartTilt V τP τ) → D'.PointsCorrespond V P τP

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
