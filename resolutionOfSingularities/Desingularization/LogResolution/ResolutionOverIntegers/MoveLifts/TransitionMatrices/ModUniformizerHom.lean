import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.CoeffwiseGradedProjection
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

universe u

namespace TorsorGrading

open MvPolynomial DirectSum

section
variable {p : ℕ} [Fact p.Prime] {n nB lv : ℕ} {S : Type u} [CommRing S] {SB : Type u} [CommRing SB]
  {C : LogChart n S} {CB : LogChart nB SB} {B : BaseChartLift p CB lv C} {N : ℕ} {S₁ : Type u} [CommRing S₁]

noncomputable def modUniformizerHom (G : DeformationData p B N S₁) :
    Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) →+* Localization.Away G.h₀ :=
  G.modπ.toRingHom.comp (Ideal.Quotient.mk _)

end

end TorsorGrading

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
