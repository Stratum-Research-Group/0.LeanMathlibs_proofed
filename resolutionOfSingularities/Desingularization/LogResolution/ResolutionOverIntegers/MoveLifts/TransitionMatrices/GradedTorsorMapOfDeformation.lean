import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SpecialFiberCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization MvPolynomial

universe u

namespace TorsorGrading

theorem modUniformizerHom_apply {p : ℕ} [Fact p.Prime] {n nB lv : ℕ} {S : Type u} [CommRing S] {SB : Type u} [CommRing SB]
    {C : LogChart n S} {CB : LogChart nB SB} {B : BaseChartLift p CB lv C} {N : ℕ} {S₁ : Type u} [CommRing S₁]
    (G : DeformationData p B N S₁) (x : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g)) :
    modUniformizerHom G x = G.modπ (Ideal.Quotient.mk _ x) := rfl

theorem right_inv_eq_mul_of_mul_eq {R : Type*} [CommRing R] {tl tm ol om U : R} (h1 : ol * om = 1) (h2 : tl * tm = 1)
    (h3 : tl * U = ol) : tm = om * U := by
  linear_combination (-tm) * h1 - (om * tm) * h3 + (om * U) * h2

theorem eq_of_mul_eq_one_of_eq {R : Type*} [CommRing R] {tl tm ol om : R} (h1 : ol * om = 1) (h2 : tl * tm = 1)
    (hf : tl = ol) : tm = om := by
  linear_combination (-tm) * h1 + om * h2 - (tm * om) * hf

end TorsorGrading

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
