import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QIdealTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)]

structure TiltPair (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] (jj : ℕ) where
  F : EquivariantBoundaryVariety Λ K jj
  Fb : EquivariantBoundaryVariety kb Kb jj
  ch : Set (DoubleChart (p := p) Λ K kb Kb)
  snc : ∀ R ∈ F.X, IsSncAt (pullback F.X F.π) R
  sncb : ∀ R ∈ Fb.X, IsSncAt (pullback Fb.X Fb.π) R
  chR : ∀ D ∈ ch, IsNormalAffineChart D.R ∧ spec D.R ⊆ F.X ∧
    ∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.ι (∏ i, D.C.coord i ^ D.C.α i) : D.R) : K)}
  chRb : ∀ D ∈ ch, IsNormalAffineChart D.Rb ∧ spec D.Rb ⊆ Fb.X ∧
    ∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.ιb (∏ i, D.C.coord i ^ D.C.α i) : D.Rb) : Kb)}
  cov : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ D ∈ ch, R ∈ spec D.R
  covb : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∃ D ∈ ch, R ∈ spec D.Rb
  indep : ∀ D ∈ ch, ∀ D' ∈ ch, ∀ (P : UntiltPoint V Λ K) (τP : TiltPoint V kb Kb), D.Corresponds V P τP →
    (∃ j, D'.IsLiftOf V P j) → (∃ τ, D'.IsTiltOf V τP τ) → D'.Corresponds V P τP

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
