import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

universe w w'

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : LogChart n S} {CB : LogChart nB SB} {B : BaseChartLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

abbrev AwayQuotientRing (G : EtaleDeformationData p B N S₁) (g : S₁) : Type w := Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g)

abbrev BoundaryQuotientRing (G : EtaleDeformationData p B N S₁) (g : S₁) : Type w :=
  AwayQuotientRing G g ⧸ Ideal.span {(algebraMap _ (AwayQuotientRing G g) (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))}

noncomputable def toBoundaryQuotient (G : EtaleDeformationData p B N S₁) (g : S₁) : S₁ →+* BoundaryQuotientRing G g :=
  (Ideal.Quotient.mk (Ideal.span {(algebraMap _ (AwayQuotientRing G g)
      (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))})).comp
    ((algebraMap _ (AwayQuotientRing G g)).comp (Ideal.Quotient.mk (Ideal.span {G.FFn})))

theorem toBoundaryQuotient_apply (G : EtaleDeformationData p B N S₁) (g : S₁) (z : S₁) :
    toBoundaryQuotient G g z = Ideal.Quotient.mk (Ideal.span {(algebraMap _ (AwayQuotientRing G g)
      (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))})
      (algebraMap _ (AwayQuotientRing G g) (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)) := rfl

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction
