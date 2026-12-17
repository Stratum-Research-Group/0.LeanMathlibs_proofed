import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.QuotientLiftMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.QuotientRelations
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {n nB N : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB 0 C}

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) : Type u :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.toAwayRing (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (z : S₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀ :=
  algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)

section
variable (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀)]
  (f : (SB ⧸ Ideal.span {CB.equation p}) →+* (S ⧸ Ideal.span {C.equation p}))
  (hf1 : ∀ sB, f (Ideal.Quotient.mk _ sB) = Ideal.Quotient.mk _ (B.L.Φ sB))
  (T : S →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀)) (hT1 : T (C.equation p) = 0)
  (hT2 : ∀ sB, T (B.L.Φ sB) = algebraMap _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.toAwayRing G g₀ (G.ψ sB)))
include hf1 hT1 hT2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.restrictionAway_toAwayRing_lift (sB : SB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.toAwayRing G g₀ (G.ψ sB)) = f (Ideal.Quotient.mk _ sB) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.restriction_lift, hf1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.restrictionAway_compatible [IsDomain (S ⧸ Ideal.span {C.equation p})] (hinj : Function.Injective f)
    (hfrac : ∀ x, ∃ a c, c ≠ 0 ∧ f c * x = f a) (s : S) (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀)
    (h : T s * algebraMap _ _ y = algebraMap _ _ x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg x = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y * Ideal.Quotient.mk _ s := by
  obtain ⟨a, c, hc, hac⟩ := hfrac (Ideal.Quotient.mk _ s)
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  have hac' := hac
  rw [hf1, hf1] at hac'
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.map_mul_eq_of_quotient_relation T hT1 (B.L.Φ a') (B.L.Φ c') s hac'
  rw [hT2, hT2] at hT
  have h3 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.toAwayRing G g₀ (G.ψ c') * x) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing G g₀)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.toAwayRing G g₀ (G.ψ a') * y) := by
    rw [map_mul, map_mul, ← h, ← hT]; ring
  have h5 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) (IsFractionRing.injective _ _ h3)
  rw [map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.restrictionAway_toAwayRing_lift G g₀ hg f hf1 T hT1 hT2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.restrictionAway_toAwayRing_lift G g₀ hg f hf1 T hT1 hT2] at h5
  have hfc : f (Ideal.Quotient.mk _ c') ≠ 0 := (map_ne_zero_iff f hinj).2 hc
  apply mul_left_cancel₀ hfc
  rw [h5, ← hac]; ring

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing
