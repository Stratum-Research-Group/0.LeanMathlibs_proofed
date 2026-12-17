import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftOfOpenImmersion
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.QuotientLiftMap
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB : Type u} [CommRing S] [CommRing SB]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {S₁ : Type u} [CommRing S₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_numerator_of_restrictionAway (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g = 1)
    (w : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g)) (v : S ⧸ Ideal.span {C.equation p})
    (hv : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g hg w = v) : ∃ (z : S₁) (m : ℕ),
      w * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) g) ^ m =
        algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G z = v := by
  obtain ⟨m', q', hq'⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (Ideal.span {G.FFn}) g) w
  obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective q'
  refine ⟨z', m', hq', ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk G _ hg, ← hq', map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, hg, one_pow, mul_one, hv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.restriction_lift (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (sB : SB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G (G.ψ sB) = Ideal.Quotient.mk _ (B.L.Φ sB) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient, G.hrψ]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.quotientLiftMap (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) :
    SB ⧸ Ideal.span {CB.equation p} →+* S₁ ⧸ Ideal.span {G.FFn} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp G.ψ) (fun a ha => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨v₀, -, hv⟩ := G.baseEquation_eq_unit_mul
    rw [RingHom.comp_apply, map_mul, hv, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.quotientLiftMap_mk (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (sB : SB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.quotientLiftMap G (Ideal.Quotient.mk _ sB) = Ideal.Quotient.mk _ (G.ψ sB) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.QuotientLiftMap
