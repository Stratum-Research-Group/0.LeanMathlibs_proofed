import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ReducedPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ZeroSection
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe w w'

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.AwayQuotient (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : Type w := Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.AwayQuotientModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : Type w :=
  AwayQuotient G g ⧸ Ideal.span {(algebraMap _ (AwayQuotient G g) (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : S₁ →+* AwayQuotientModMonomial G g :=
  (Ideal.Quotient.mk (Ideal.span {(algebraMap _ (AwayQuotient G g)
      (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))})).comp
    ((algebraMap _ (AwayQuotient G g)).comp (Ideal.Quotient.mk (Ideal.span {G.FFn})))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toModMonomial_apply (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) (z : S₁) :
    toModMonomial G g z = Ideal.Quotient.mk (Ideal.span {(algebraMap _ (AwayQuotient G g)
      (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))})
      (algebraMap _ (AwayQuotient G g) (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toModMonomial_chartMap_monomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : toModMonomial G g (G.ι₁ (∏ k, C.coord k ^ C.α k)) = 0 := by
  rw [toModMonomial_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toModMonomial_naturalEquation (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : toModMonomial G g G.FFn = 0 := by
  have h : Ideal.Quotient.mk (Ideal.span {G.FFn}) G.FFn = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [toModMonomial_apply, h, map_zero, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toModMonomial_chartMap_definingEquation (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : toModMonomial G g (G.ι₁ (C.definingEquation p)) = 0 := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range (toModMonomial G g) _ (fun i => by rw [map_mul, map_mul, toModMonomial_chartMap_monomial, zero_mul, zero_mul]) G.hFFmod
  rw [map_sub, toModMonomial_naturalEquation, zero_sub, neg_eq_zero] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toModMonomial_chartMap_natCast (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : toModMonomial G g (G.ι₁ (p : S)) = 0 := by
  have h := toModMonomial_chartMap_definingEquation G g
  simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, toModMonomial_chartMap_monomial, zero_mul, sub_zero] at h
  exact h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.quotientPMonomialToModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : QuotientPMonomial p C →+* AwayQuotientModMonomial G g :=
  Ideal.Quotient.lift _ ((toModMonomial G g).comp G.ι₁) (fun a ha => by
    have hle : Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k} ≤ RingHom.ker ((toModMonomial G g).comp G.ι₁) := by
      refine Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩)
      · exact RingHom.mem_ker.mpr (toModMonomial_chartMap_natCast G g)
      · exact RingHom.mem_ker.mpr (toModMonomial_chartMap_monomial G g)
    exact RingHom.mem_ker.mp (hle ha))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.polyToModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) : MvPolynomial (Fin nB) (QuotientPMonomial p C) →+* AwayQuotientModMonomial G g :=
  MvPolynomial.eval₂Hom (quotientPMonomialToModMonomial G g) (fun i => toModMonomial G g (G.bv i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.map_eq_zero_of_mem_span_natCast_monomial {T : Type*} [CommRing T] (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (f : S₁ →+* T) (h1 : f (G.ι₁ (p : S)) = 0)
    (h2 : f (G.ι₁ (∏ k, C.coord k ^ C.α k)) = 0) {z : S₁} (hz : z ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ 1) : f z = 0 := by
  rw [pow_one] at hz
  have hle : Ideal.span {(p : S₁), G.ι₁ C.monomial} ≤ RingHom.ker f := by
    refine Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩)
    · rw [map_natCast G.ι₁] at h1; exact RingHom.mem_ker.mpr h1
    · exact RingHom.mem_ker.mpr h2
  exact RingHom.mem_ker.mp (hle hz)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toReducedPoly_eq_reducePoly_of_sub_mem (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) {z : S₁} {y : MvPolynomial (Fin nB) S}
    (hz : z - MvPolynomial.eval₂Hom G.ι₁ G.bv y ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ 1) :
    toReducedPoly G hN z = reducePoly (C := C) y := by
  have h1 := map_eq_zero_of_mem_span_natCast_monomial G (toReducedPoly G hN) (by rw [toReducedPoly_chartMap, mk_p, map_zero]) (by rw [toReducedPoly_chartMap, mk_monomial, map_zero]) hz
  rwa [map_sub, sub_eq_zero, toReducedPoly_eval₂Hom] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.polyToModMonomial_toReducedPoly (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (g : S₁) (hN : 1 ≤ N) (z : S₁) : polyToModMonomial G g (toReducedPoly G hN z) = toModMonomial G g z := by
  have hext : (polyToModMonomial G g).comp (reducePoly (C := C)) = (toModMonomial G g).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun i => ?_)
    · simp [polyToModMonomial, quotientPMonomialToModMonomial]
    · simp [polyToModMonomial]
  obtain ⟨y, hz⟩ := G.c3 1 z
  have h1 := map_eq_zero_of_mem_span_natCast_monomial G (toModMonomial G g) (toModMonomial_chartMap_natCast G g) (toModMonomial_chartMap_monomial G g) hz
  rw [map_sub, sub_eq_zero] at h1
  rw [toReducedPoly_eq_reducePoly_of_sub_mem G hN hz, h1]
  exact RingHom.congr_fun hext y

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.quotientToAwayReduced (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) :
    S₁ ⧸ Ideal.span {G.FFn} →+* Localization.Away (toReducedPoly G hN g) :=
  Ideal.Quotient.lift _ ((algebraMap _ _).comp (toReducedPoly G hN)) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, map_mul, φ_naturalEquation, mul_zero, map_zero])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.awayQuotientToAwayReduced (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) : AwayQuotient G g →+* Localization.Away (toReducedPoly G hN g) :=
  IsLocalization.Away.lift (S := AwayQuotient G g) (Ideal.Quotient.mk (Ideal.span {G.FFn}) g) (g := quotientToAwayReduced G hN g) (by
    simp only [quotientToAwayReduced, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    exact IsLocalization.Away.algebraMap_isUnit _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.quotientToAwayReduced_mk (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g z : S₁) :
    quotientToAwayReduced G hN g (Ideal.Quotient.mk (Ideal.span {G.FFn}) z) = algebraMap _ _ (toReducedPoly G hN z) := by
  rw [quotientToAwayReduced, Ideal.Quotient.lift_mk, RingHom.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.awayQuotientToAwayReduced_algebraMap_mk (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g z : S₁) :
    awayQuotientToAwayReduced G hN g (algebraMap _ (AwayQuotient G g) (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)) = algebraMap _ _ (toReducedPoly G hN z) := by
  rw [awayQuotientToAwayReduced, IsLocalization.Away.lift_eq, quotientToAwayReduced_mk]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.modMonomialToAwayReduced (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) : AwayQuotientModMonomial G g →+* Localization.Away (toReducedPoly G hN g) :=
  Ideal.Quotient.lift _ (awayQuotientToAwayReduced G hN g) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, awayQuotientToAwayReduced_algebraMap_mk, toReducedPoly_chartMap, mk_monomial, map_zero, map_zero, mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.modMonomialToAwayReduced_toModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) (z : S₁) :
    modMonomialToAwayReduced G hN g (toModMonomial G g z) = algebraMap _ _ (toReducedPoly G hN z) := by
  rw [toModMonomial_apply, modMonomialToAwayReduced, Ideal.Quotient.lift_mk, awayQuotientToAwayReduced_algebraMap_mk]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.awayReducedToModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) : Localization.Away (toReducedPoly G hN g) →+* AwayQuotientModMonomial G g :=
  IsLocalization.Away.lift (S := Localization.Away (toReducedPoly G hN g)) (toReducedPoly G hN g) (g := polyToModMonomial G g) (by
    rw [polyToModMonomial_toReducedPoly]
    exact (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk (Ideal.span {G.FFn}) g)).map
      (Ideal.Quotient.mk _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.awayReducedToModMonomial_algebraMap (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) (w : MvPolynomial (Fin nB) (QuotientPMonomial p C)) :
    awayReducedToModMonomial G hN g (algebraMap _ _ w) = polyToModMonomial G g w :=
  IsLocalization.Away.lift_eq _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.modMonomialToAwayReduced_comp_awayReducedToModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) :
    (modMonomialToAwayReduced G hN g).comp (awayReducedToModMonomial G hN g) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (toReducedPoly G hN g)) (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp only [RingHom.comp_apply, RingHom.id_apply, awayReducedToModMonomial_algebraMap]
    rw [polyToModMonomial, MvPolynomial.eval₂Hom_C, quotientPMonomialToModMonomial, Ideal.Quotient.lift_mk, RingHom.comp_apply, modMonomialToAwayReduced_toModMonomial, toReducedPoly_chartMap]
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayReducedToModMonomial_algebraMap]
    rw [polyToModMonomial, MvPolynomial.eval₂Hom_X', modMonomialToAwayReduced_toModMonomial, φ_polydiscVar]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.awayReducedToModMonomial_comp_modMonomialToAwayReduced (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) :
    (awayReducedToModMonomial G hN g).comp (modMonomialToAwayReduced G hN g) = RingHom.id _ := by
  refine Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {G.FFn}) g)) (Ideal.Quotient.ringHom_ext (RingHom.ext fun z => ?_)))
  have h := modMonomialToAwayReduced_toModMonomial G hN g z
  simp only [RingHom.comp_apply, RingHom.id_apply]
  simp only [toModMonomial, RingHom.comp_apply] at h
  rw [h, awayReducedToModMonomial_algebraMap, polyToModMonomial_toReducedPoly]
  rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.modMonomialEquivAwayReduced (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) : AwayQuotientModMonomial G g ≃+* Localization.Away (toReducedPoly G hN g) :=
  RingEquiv.ofRingHom (modMonomialToAwayReduced G hN g) (awayReducedToModMonomial G hN g) (modMonomialToAwayReduced_comp_awayReducedToModMonomial G hN g) (awayReducedToModMonomial_comp_modMonomialToAwayReduced G hN g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.modMonomialEquivAwayReduced_toModMonomial (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) (z : S₁) :
    modMonomialEquivAwayReduced G hN g (toModMonomial G g z) = algebraMap _ _ (toReducedPoly G hN z) :=
  modMonomialToAwayReduced_toModMonomial G hN g z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.constantCoeff_toReducedPoly_eq_one (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (g : S₁) (hg : zeroSectionModMonomial G g = 1) :
    MvPolynomial.constantCoeff (toReducedPoly G hN g) = 1 := by
  obtain ⟨y, hz⟩ := G.c3 1 g
  have hle : Ideal.span {C.definingEquation p} ≤ Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k} :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.Quotient.eq_zero_iff_mem.mp mk_definingEquation))
  have h1 := congrArg (Ideal.Quotient.factor hle) hg
  rw [zeroSectionModMonomial, RingHom.comp_apply, Ideal.Quotient.factor_mk, map_one] at h1
  have h2 := map_eq_zero_of_mem_span_natCast_monomial G ((Ideal.Quotient.mk (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k})).comp (zeroSection G))
    (by rw [RingHom.comp_apply, zeroSection_chartMap, mk_p]) (by rw [RingHom.comp_apply, zeroSection_chartMap, mk_monomial]) hz
  rw [map_sub, sub_eq_zero, RingHom.comp_apply, RingHom.comp_apply, zeroSection_eval₂Hom, h1] at h2
  rw [toReducedPoly_eq_reducePoly_of_sub_mem G hN hz, MvPolynomial.constantCoeff_map]
  exact h2.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection
