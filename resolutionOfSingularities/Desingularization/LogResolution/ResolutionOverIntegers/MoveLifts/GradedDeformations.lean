import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (p : ℕ) [Fact p.Prime]

structure GradedChartAt (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : PointSpace k K')
    (R : Subalgebra k K') where
  c : BoundaryZariskiChart p (pullback X'.F.X X'.F.π) V
  cB : BoundaryZariskiChart p F₀.π F₀.X
  B : BaseChartLift p cB.C l c.C
  mem : R ∈ spec c.A
  hΦ : ∀ sB, ((c.σ (B.L.Φ sB) : c.A) : K') = algebraMap K K' ((cB.σ sB : cB.A) : K)
  hv : ∀ a, ((c.σ (B.v a) : c.A) : K') = X'.v a
  dom : IsDomain (c.S ⧸ Ideal.span {(p : c.S)})
  domx : ∀ i ∈ c.C.xs, IsDomain (c.S ⧸ Ideal.span {(p : c.S), c.C.coord i})
  inv : X'.F.G.IsHomogeneous c.A
  𝒜 : (Fin l → ℤ) → AddSubgroup c.S
  grA : GradedRing 𝒜
  wt : Fin c.n → Fin l → ℤ
  hwt : ∀ i, c.C.coord i ∈ 𝒜 (wt i)
  hFF0 : c.C.equation p ∈ 𝒜 0
  hσ : ∀ l s, s ∈ 𝒜 l → ((c.σ s : c.A) : K') ∈ X'.F.G.pc l

structure GradedDeformationAt (F₀ : EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : PointSpace k K')
    (R : Subalgebra k K') extends GradedChartAt p F₀ X' V R where
  S₁ : Type u
  [instCommRingDeformationRing : CommRing S₁]
  G : DeformationData p B N S₁
  𝒜₁ : (Fin l → ℤ) → AddSubgroup S₁
  grA₁ : GradedRing 𝒜₁
  hι₁ : ∀ l s, s ∈ 𝒜 l → G.ι₁ s ∈ 𝒜₁ l
  hb0 : ∀ i, G.bv i ∈ 𝒜₁ 0
  hψ0 : ∀ sB, G.ψ sB ∈ 𝒜₁ 0
  hFFn0 : G.FFn ∈ 𝒜₁ 0
  hg0 : G.g ∈ 𝒜₁ 0
  htS : ∀ l s, s ∈ 𝒜 l → ∃ z ∈ 𝒜₁ l, ∃ m : ℕ, G.tS s * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) ^ m =
    algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)
  hu0 : ∀ i ∈ c.C.xs, ∃ z ∈ 𝒜₁ 0, ∃ m : ℕ, G.u i * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) ^ m =
    algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)

attribute [instance] GradedDeformationAt.instCommRingDeformationRing

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
