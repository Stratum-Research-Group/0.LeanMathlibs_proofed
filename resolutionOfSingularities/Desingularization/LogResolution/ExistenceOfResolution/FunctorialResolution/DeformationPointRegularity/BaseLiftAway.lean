import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.FractionRingLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.RegularLocalization
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.BaseLiftAway

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {n nB N : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB 0 C}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) :
    SB →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) :=
  (algebraMap (S₁ ⧸ Ideal.span {G.FFn}) _).comp ((Ideal.Quotient.mk (Ideal.span {G.FFn})).comp G.ψ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway_apply (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (sB : SB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ sB = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ψ sB)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1) (sB : SB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ sB) = Ideal.Quotient.mk _ (B.L.Φ sB) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.deformationRestriction_baseMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_inclusion (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ s))) =
      Ideal.Quotient.mk _ s := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.coordinate_dvd_monomial (i : Fin n) (hi : i ∈ C.xs) : C.coord i ∣ ∏ j, C.coord j ^ C.α j :=
  (dvd_pow_self (C.coord i) (by have := C.α_pos i hi; omega)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_baseLiftAway_eq (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) {F : Type u} [CommRing F]
    [Algebra (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)) F]
    (T : S →+* F) (hT1 : T (C.equation p) = 0)
    (hψ : ∀ sB, T (B.L.Φ sB) = algebraMap _ F (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ sB)) (a c : SB) (s : S)
    (h : Ideal.Quotient.mk (Ideal.span {C.equation p}) (B.L.Φ c) * Ideal.Quotient.mk _ s =
      Ideal.Quotient.mk _ (B.L.Φ a)) :
    T s * algebraMap _ F (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ c) = algebraMap _ F (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ a) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_eq_of_quotient_relation T hT1 (B.L.Φ a) (B.L.Φ c) s h
  rw [hψ, hψ] at this
  rw [mul_comm]; exact this

variable [IsDomain (S ⧸ Ideal.span {C.equation p})]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_eq_mul_of_fraction_relation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1)
    [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))]
    (T : S →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))) (hT1 : T (C.equation p) = 0)
    (hψ : ∀ sB, T (B.L.Φ sB) = algebraMap _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ sB)) (a c : SB) (s : S)
    (hc : Ideal.Quotient.mk (Ideal.span {C.equation p}) (B.L.Φ c) ≠ 0)
    (h : Ideal.Quotient.mk (Ideal.span {C.equation p}) (B.L.Φ c) * Ideal.Quotient.mk _ s =
      Ideal.Quotient.mk _ (B.L.Φ a))
    (x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
    (hxy : T s * algebraMap _ _ y = algebraMap _ _ x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg x = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y * Ideal.Quotient.mk _ s := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_baseLiftAway_eq G g₀ T hT1 hψ a c s h
  have h2 : algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)))
      (x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ c) = algebraMap _ _ (y * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ a) := by
    rw [map_mul, map_mul, ← hxy, ← h1]; ring
  have h3 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) (IsFractionRing.injective _ _ h2)
  rw [map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, ← h] at h3
  exact mul_right_cancel₀ hc (by linear_combination h3)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_eq_of_fraction_relation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1)
    [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))]
    (T : S →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))) (hT1 : T (C.equation p) = 0)
    (hψ : ∀ sB, T (B.L.Φ sB) = algebraMap _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ sB)) (a c : SB) (t : S)
    (hc : Ideal.Quotient.mk (Ideal.span {C.equation p}) (B.L.Φ c) ≠ 0) (ht : Ideal.Quotient.mk (Ideal.span {C.equation p}) t ≠ 0)
    (h : Ideal.Quotient.mk (Ideal.span {C.equation p}) (B.L.Φ c) * Ideal.Quotient.mk _ t =
      Ideal.Quotient.mk _ (B.L.Φ a))
    (x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
    (hxy : T t * algebraMap _ _ y =
      algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ t))) * algebraMap _ _ x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg x = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_baseLiftAway_eq G g₀ T hT1 hψ a c t h
  have h2 : algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)))
      (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ t)) * x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ c) = algebraMap _ _ (y * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G g₀ a) := by
    rw [map_mul, map_mul, map_mul, ← h1, ← hxy]; ring
  have h3 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) (IsFractionRing.injective _ _ h2)
  rw [map_mul, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_inclusion, ← h] at h3
  have hne : Ideal.Quotient.mk (Ideal.span {C.equation p}) t * Ideal.Quotient.mk (Ideal.span {C.equation p}) (B.L.Φ c) ≠ 0 :=
    mul_ne_zero ht hc
  exact mul_right_cancel₀ hne (by linear_combination h3)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.BaseLiftAway
