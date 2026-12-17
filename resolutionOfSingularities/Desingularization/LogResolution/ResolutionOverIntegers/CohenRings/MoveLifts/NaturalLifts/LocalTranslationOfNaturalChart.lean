import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AwayRingHomExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorMovePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

universe w w'

namespace NaturalChartTranslation

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
variable {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

abbrev localizedQuotient (G : NaturalPolydiscChart p B N S₁) : Type w := G.O'

noncomputable def structureMap (G : NaturalPolydiscChart p B N S₁) : S₁ →+* localizedQuotient G :=
  G.φ.comp (Ideal.Quotient.mk (Ideal.span {G.FFn}))

noncomputable abbrev denominatorPoly (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : MvPolynomial (Fin nB) (TorsorCoordRing p C r') :=
  MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')) G.h₀

noncomputable abbrev awayMapBaseChange (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : Localization.Away G.h₀ →+* Localization.Away (denominatorPoly G r') :=
  Localization.awayMap (MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r'))) G.h₀

noncomputable def reductionToAway (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : localizedQuotient G →+* Localization.Away (denominatorPoly G r') :=
  (awayMapBaseChange G r').comp (G.modπ.toRingHom.comp (Ideal.Quotient.mk _))

noncomputable abbrev torsorCoordRingToAway (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : TorsorCoordRing p C r' →+* Localization.Away (denominatorPoly G r') :=
  (algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away (denominatorPoly G r'))).comp MvPolynomial.C

noncomputable abbrev lambdaVar (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (k : Fin n ⊕ Fin r') : TorsorCoordRing p C r' :=
  algebraMap _ _ (MvPolynomial.X k : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))

theorem structureMap_apply (G : NaturalPolydiscChart p B N S₁) (y : S₁) :
    structureMap G y = G.φ (Ideal.Quotient.mk (Ideal.span {G.FFn}) y) := rfl

theorem reductionToAway_apply (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (x : localizedQuotient G) :
    reductionToAway G r' x = awayMapBaseChange G r' (G.modπ (Ideal.Quotient.mk _ x)) := rfl

theorem reductionToAway_chartMap_monomial_eq_zero (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : reductionToAway G r' (structureMap G (G.ι₁ (∏ k, C.coord k ^ C.α k))) = 0 := by
  rw [reductionToAway_apply]
  exact (congrArg (awayMapBaseChange G r') ((congrArg G.modπ (Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [structureMap_apply]; exact Ideal.mem_span_singleton_self _))).trans (map_zero _))).trans (map_zero _)

theorem awayMapBaseChange_algebraMap (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (z : MvPolynomial (Fin nB) (QuotientPMonomial p C)) :
    awayMapBaseChange G r' (algebraMap _ _ z) = algebraMap _ _ (MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')) z) := by
  simp only [awayMapBaseChange, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

theorem algebraMap_quotientPMonomial_eq_C (r' : ℕ) (x : QuotientPMonomial p C) :
    algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r') x = algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) :=
  rfl

theorem reductionToAway_chartMap (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (s : S) :
    reductionToAway G r' (structureMap G (G.ι₁ s)) = torsorCoordRingToAway G r' (ofChartRing (p := p) (r' := r') C s) := by
  have h : G.modπ (Ideal.Quotient.mk _ (structureMap G (G.ι₁ s))) =
      algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : QuotientPMonomial p C)) := G.hmod_s s
  rw [reductionToAway_apply, h, awayMapBaseChange_algebraMap, MvPolynomial.map_C]
  rfl

theorem reductionToAway_polydiscVar (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (i : Fin nB) :
    reductionToAway G r' (structureMap G (G.bv i)) = algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin nB) (TorsorCoordRing p C r')) := by
  have h : G.modπ (Ideal.Quotient.mk _ (structureMap G (G.bv i))) =
      algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin nB) (QuotientPMonomial p C)) := G.hmod_b i
  rw [reductionToAway_apply, h, awayMapBaseChange_algebraMap, MvPolynomial.map_X]

theorem lift_monomial (G : NaturalPolydiscChart p B N S₁) :
    G.tS (∏ k, C.coord k ^ C.α k) = structureMap G (G.ι₁ (∏ k, C.coord k ^ C.α k)) * ∏ k, G.u k ^ C.α k := by
  simp only [map_prod, map_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_pow]
  by_cases hk : k ∈ C.xs
  · rw [(G.hu k hk).2]; rfl
  · simp [C.α_zero k hk]

noncomputable def liftMap (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : S →+* Localization.Away (denominatorPoly G r') := (reductionToAway G r').comp G.tS

theorem liftMap_apply (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (s : S) : liftMap G r' s = reductionToAway G r' (G.tS s) := rfl

theorem liftMap_monomial_eq_zero (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : liftMap G r' (∏ k, C.coord k ^ C.α k) = 0 := by
  rw [liftMap_apply, lift_monomial, map_mul, reductionToAway_chartMap_monomial_eq_zero, zero_mul]

theorem liftMap_p_eq_zero (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : liftMap G r' (p : S) = 0 := by
  have h := G.lift_equation
  rw [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, sub_eq_zero] at h
  rw [liftMap_apply, h, map_mul, ← liftMap_apply, liftMap_monomial_eq_zero, zero_mul]

noncomputable def liftMapModP (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : QuotientPMonomial p C →+* Localization.Away (denominatorPoly G r') :=
  Ideal.Quotient.lift _ (liftMap G r') (by
    have hle : Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i} ≤ RingHom.ker (liftMap G r') := by
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact liftMap_p_eq_zero G r'
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact liftMap_monomial_eq_zero G r'
    exact fun a ha => hle ha)

theorem liftMapModP_mk (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (s : S) : liftMapModP G r' (Ideal.Quotient.mk _ s) = liftMap G r' s :=
  Ideal.Quotient.lift_mk _ _ _

theorem isUnit_reductionToAway_unit (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) {i : Fin n} (hi : i ∈ C.xs) : IsUnit (reductionToAway G r' (G.u i)) :=
  (G.hu i hi).1.map _

noncomputable def variableImage (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : Fin n ⊕ Fin r' → Localization.Away (denominatorPoly G r')
  | Sum.inl i => if i ∈ C.xs then torsorCoordRingToAway G r' (lambdaVar (p := p) C r' (Sum.inl i)) * Ring.inverse (reductionToAway G r' (G.u i))
      else torsorCoordRingToAway G r' (lambdaVar (p := p) C r' (Sum.inl i))
  | Sum.inr e => torsorCoordRingToAway G r' (lambdaVar (p := p) C r' (Sum.inr e))

theorem isUnit_lambdaVar_inl (r' : ℕ) {i : Fin n} (hi : i ∈ C.xs) : IsUnit (lambdaVar (p := p) C r' (Sum.inl i)) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap _ (TorsorCoordRing p C r'))
    ((Finset.dvd_prod_of_mem (fun k => (MvPolynomial.X (Sum.inl k) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) hi).mul_right
      (∏ e : Fin r', MvPolynomial.X (Sum.inr e))))
    (IsLocalization.Away.algebraMap_isUnit _)

theorem isUnit_lambdaVar_inr (r' : ℕ) (e : Fin r') : IsUnit (lambdaVar (p := p) C r' (Sum.inr e)) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap _ (TorsorCoordRing p C r'))
    ((Finset.dvd_prod_of_mem (fun k => (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))
      (Finset.mem_univ e)).mul_left (∏ i ∈ C.xs, MvPolynomial.X (Sum.inl i))))
    (IsLocalization.Away.algebraMap_isUnit _)

noncomputable abbrev polynomialPart (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) :
    MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C) →+* Localization.Away (denominatorPoly G r') :=
  MvPolynomial.eval₂Hom (liftMapModP G r') (variableImage G r')

theorem isUnit_eval_prod_X_logCoords (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) :
    IsUnit (polynomialPart G r' ((∏ i ∈ C.xs, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e))) := by
  rw [map_mul, map_prod, map_prod]
  refine IsUnit.mul (IsUnit.prod_iff.mpr fun i hi => ?_) (IsUnit.prod_iff.mpr fun e _ => ?_)
  · rw [MvPolynomial.eval₂Hom_X', variableImage, if_pos hi]
    exact ((isUnit_lambdaVar_inl r' hi).map _).mul
      (isUnit_reductionToAway_unit G r' hi).ringInverse
  · rw [MvPolynomial.eval₂Hom_X', variableImage]
    exact (isUnit_lambdaVar_inr r' e).map _

noncomputable def expansionMap (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : TorsorCoordRing p C r' →+* Localization.Away (denominatorPoly G r') :=
  IsLocalization.Away.lift _ (isUnit_eval_prod_X_logCoords G r')

theorem expansionMap_ofChartRing (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (s : S) : expansionMap G r' (ofChartRing (p := p) (r' := r') C s) = liftMap G r' s := by
  rw [expansionMap, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_C, liftMapModP_mk]

theorem expansionMap_lambdaVar (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (k : Fin n ⊕ Fin r') :
    expansionMap G r' (lambdaVar (p := p) C r' k) = variableImage G r' k := by
  rw [expansionMap, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X']

noncomputable def toLocalTranslation (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : LocalTranslation p C r' nB :=
  ⟨denominatorPoly G r', by rw [MvPolynomial.constantCoeff_map, G.h₀0, map_one], expansionMap G r'⟩

theorem isTauOfNaturalChart_toLocalTranslation (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : IsTauOfNaturalChart G (toLocalTranslation G r') := by
  refine ⟨rfl, fun D _ ev ev₀ hev => ?_⟩
  have hμ : ∀ y, ev (awayMapBaseChange G r' y) = ev₀ y := by
    have : ev.comp (awayMapBaseChange G r' : Localization.Away G.h₀ →+* Localization.Away (toLocalTranslation G r').h) = ev₀ :=
      IsLocalization.ringHom_ext (Submonoid.powers G.h₀)
        (RingHom.ext fun z => (congrArg ev (awayMapBaseChange_algebraMap G r' z)).trans (hev z))
    exact fun y => RingHom.congr_fun this y
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · show ev (expansionMap G r' _) = _
    rw [expansionMap_ofChartRing, liftMap_apply, reductionToAway_apply]
    exact hμ _
  · have h2 : ev₀ (G.modπ (Ideal.Quotient.mk _ (G.u i))) = ev (reductionToAway G r' (G.u i)) := (hμ _).symm
    have h4 : expansionMap G r' (lambdaVar (p := p) C r' (Sum.inl i)) * reductionToAway G r' (G.u i) = torsorCoordRingToAway G r' (lambdaVar (p := p) C r' (Sum.inl i)) := by
      rw [expansionMap_lambdaVar, variableImage, if_pos hi, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_reductionToAway_unit G r' hi), mul_one]
    have h3 : ev (expansionMap G r' (lambdaVar (p := p) C r' (Sum.inl i))) * ev (reductionToAway G r' (G.u i)) =
        ev (torsorCoordRingToAway G r' (lambdaVar (p := p) C r' (Sum.inl i))) := (map_mul ev _ _).symm.trans (congrArg ev h4)
    exact (congrArg (fun t => ev (expansionMap G r' (lambdaVar (p := p) C r' (Sum.inl i))) * t) h2).trans h3

theorem definingEquation_mem_span_p_monomial : C.definingEquation p ∈ Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i} := by
  rw [StrictLogChart.definingEquation]
  exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

noncomputable def quotientToExpansionRing (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : S ⧸ Ideal.span {C.definingEquation p} →+* TorsorCoordRing p C r' :=
  Ideal.Quotient.lift _ ((algebraMap (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) (TorsorCoordRing p C r')).comp
    (MvPolynomial.C.comp (Ideal.Quotient.mk _))) (by
    have hle : Ideal.span {C.definingEquation p} ≤ RingHom.ker ((algebraMap (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) (TorsorCoordRing p C r')).comp
        (MvPolynomial.C.comp (Ideal.Quotient.mk (Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i})))) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply,
        RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr definingEquation_mem_span_p_monomial, map_zero, map_zero]
    exact fun a ha => hle ha)

theorem quotientToExpansionRing_mk (r' : ℕ) (s : S) : quotientToExpansionRing (p := p) C r' (Ideal.Quotient.mk _ s) = ofChartRing (p := p) (r' := r') C s :=
  Ideal.Quotient.lift_mk _ _ _

theorem evaluation_comp_eq_of_section (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (ev : Localization.Away (denominatorPoly G r') →+* TorsorCoordRing p C r')
    (hev : ∀ x, ev (torsorCoordRingToAway G r' x) = x)
    (hb : ∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) = 0) :
    ∀ x : localizedQuotient G, ev (reductionToAway G r' x) = quotientToExpansionRing (p := p) C r' (G.e x) := by
  have hs : ∀ s, ev (reductionToAway G r' (structureMap G (G.ι₁ s))) = quotientToExpansionRing (p := p) C r' (G.e (structureMap G (G.ι₁ s))) := fun s => by
    have he : G.e (structureMap G (G.ι₁ s)) = Ideal.Quotient.mk _ s := G.he_s s
    rw [reductionToAway_chartMap, hev, he, quotientToExpansionRing_mk]
  have hb₁ : ∀ i, ev (reductionToAway G r' (structureMap G (G.bv i))) = 0 := fun i => by rw [reductionToAway_polydiscVar, hb]
  have hb₂ : ∀ i, quotientToExpansionRing (p := p) C r' (G.e (structureMap G (G.bv i))) = 0 := fun i => by
    have he : G.e (structureMap G (G.bv i)) = 0 := G.he_b i
    rw [he, map_zero]
  have h0 : ∀ s ∈ Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i}, ofChartRing (p := p) (r' := r') C s = 0 := fun s hs => by
    rw [ofChartRing, Ideal.Quotient.eq_zero_iff_mem.2 hs, map_zero, map_zero]
  have hp0 : ((p : ℕ) : TorsorCoordRing p C r') = 0 := by
    have := h0 p (Ideal.subset_span (Set.mem_insert _ _))
    simpa only [ofChartRing, map_natCast] using this
  have hx0 : ev (reductionToAway G r' (structureMap G (G.ι₁ C.monomial))) = 0 := by
    rw [reductionToAway_chartMap, hev]; exact h0 _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hker : ∀ f : S₁ →+* TorsorCoordRing p C r', f (G.ι₁ C.monomial) = 0 →
      Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ 1 ≤ RingHom.ker f := by
    intro f hf
    rw [pow_one, Ideal.span_le]
    rintro _ (rfl | rfl)
    exacts [(map_natCast f p).trans hp0, hf]
  have hpoly : ((ev.comp (reductionToAway G r')).comp (structureMap G)).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
      (((quotientToExpansionRing (p := p) C r').comp G.e).comp (structureMap G)).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact hs s
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      rw [hb₁, hb₂]
  have key : (ev.comp (reductionToAway G r')).comp (structureMap G) = ((quotientToExpansionRing (p := p) C r').comp G.e).comp (structureMap G) := by
    refine RingHom.ext fun z => ?_
    obtain ⟨y, hy⟩ := G.c3 1 z
    have h1 := hker ((ev.comp (reductionToAway G r')).comp (structureMap G)) hx0 hy
    have h2 := hker (((quotientToExpansionRing (p := p) C r').comp G.e).comp (structureMap G)) ((hs _).symm.trans hx0) hy
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]
    exact RingHom.congr_fun hpoly y
  have key2 : ev.comp (reductionToAway G r') = (quotientToExpansionRing (p := p) C r').comp G.e := by
    refine G.loc.ringHom_ext (fun r => ?_) fun x hx => ?_
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact RingHom.congr_fun key z
    · refine (Ideal.span_le.2 ?_ : adicIdeal p G.toNaturalPolydiscAlgebra ≤ RingHom.ker ((ev.comp (reductionToAway G r')).comp G.φ)) hx
      rintro _ (rfl | rfl)
      exacts [(map_natCast ((ev.comp (reductionToAway G r')).comp G.φ) p).trans hp0, hx0]
  exact fun x => RingHom.congr_fun key2 x

theorem comp_expansionMap_eq_id (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (ev : Localization.Away (denominatorPoly G r') →+* TorsorCoordRing p C r')
    (hev' : ∀ x, ev (torsorCoordRingToAway G r' x) = x)
    (hb : ∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) = 0) :
    ev.comp (expansionMap G r') = RingHom.id _ := by
  have hA := evaluation_comp_eq_of_section G r' ev hev' hb
  apply MoveBallIsometry.torsorCoordRing_ringHom_ext C
  · intro s
    show ev (expansionMap G r' _) = _
    rw [expansionMap_ofChartRing, liftMap_apply, hA, G.he_t]
    exact quotientToExpansionRing_mk r' s
  · intro k
    show ev (expansionMap G r' (lambdaVar (p := p) C r' k)) = lambdaVar (p := p) C r' k
    rw [expansionMap_lambdaVar]
    rcases k with i | e
    · by_cases hi : i ∈ C.xs
      · have h1 : ev (reductionToAway G r' (G.u i)) = 1 := by rw [hA, G.he_u i hi, map_one]
        have h2 : ev (Ring.inverse (reductionToAway G r' (G.u i))) = 1 := by
          have := congrArg ev (Ring.inverse_mul_cancel _ (isUnit_reductionToAway_unit G r' hi))
          rwa [map_mul, h1, mul_one, map_one] at this
        rw [variableImage, if_pos hi, map_mul, h2, mul_one, hev']
      · rw [variableImage, if_neg hi, hev']
    · rw [variableImage, hev']

theorem identityOnZeroSection_toLocalTranslation (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : IdentityOnZeroSection (toLocalTranslation G r') := by
  intro ev hev hb
  exact comp_expansionMap_eq_id G r' ev (fun x => RingHom.congr_fun hev x) hb

theorem monomial_dvd_baseMonomialPow (B : BaseLogLift p CB l C) (hN : 1 ≤ N) : (∏ k, C.coord k ^ C.α k) ∣ baseMonomialPow p B N := by
  have h : (∏ i, CB.coord i ^ (N * CB.α i)) = (∏ i, CB.coord i ^ CB.α i) ^ N := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  show _ ∣ B.L.Φ (∏ i, CB.coord i ^ (N * CB.α i))
  rw [h, map_pow, B.L.hπ]
  exact dvd_pow (dvd_mul_right _ _) (by omega)

set_option synthInstance.maxHeartbeats 80000 in
theorem fixesTorsorCoords_toLocalTranslation (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) (hN : 1 ≤ N) : FixesTorsorCoords B (toLocalTranslation G r') := by
  refine ⟨fun i hi => ?_, fun e => ?_, fun sB => ?_⟩
  · show expansionMap G r' (ofChartRing (p := p) (r' := r') C (C.coord i) * lambdaVar (p := p) C r' (Sum.inl i)) =
      torsorCoordRingToAway G r' (ofChartRing (p := p) (r' := r') C (C.coord i) * lambdaVar (p := p) C r' (Sum.inl i))
    have h' : G.tS (C.coord i) = structureMap G (G.ι₁ (C.coord i)) * G.u i := (G.hu i hi).2
    rw [map_mul, map_mul, expansionMap_ofChartRing, expansionMap_lambdaVar, liftMap_apply, h', map_mul, reductionToAway_chartMap, variableImage, if_pos hi,
      mul_mul_mul_comm, Ring.mul_inverse_cancel _ (isUnit_reductionToAway_unit G r' hi), mul_one]
  · show expansionMap G r' (lambdaVar (p := p) C r' (Sum.inr e)) = torsorCoordRingToAway G r' (lambdaVar (p := p) C r' (Sum.inr e))
    rw [expansionMap_lambdaVar, variableImage]
  · show expansionMap G r' (ofChartRing (p := p) (r' := r') C (B.L.Φ sB)) = torsorCoordRingToAway G r' (ofChartRing (p := p) (r' := r') C (B.L.Φ sB))
    have h' : G.tS (B.L.Φ sB) = structureMap G (G.ψ sB) := G.htΦ sB
    have hT : reductionToAway G r' (structureMap G (G.ι₁ (baseMonomialPow p B N))) = 0 := by
      obtain ⟨c, hc⟩ := monomial_dvd_baseMonomialPow B hN
      rw [hc, map_mul, map_mul, map_mul, reductionToAway_chartMap_monomial_eq_zero, zero_mul]
    have hle : Ideal.span (Set.range fun i => G.ι₁ (baseMonomialPow p B N) * G.bv i) ≤
        RingHom.ker ((reductionToAway G r').comp (structureMap G)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_mul, map_mul, hT, zero_mul]
    have h3 := hle (G.hψΦ sB)
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.map_sub, RingHom.map_sub, sub_eq_zero] at h3
    rw [expansionMap_ofChartRing, liftMap_apply, h', h3, reductionToAway_chartMap]

theorem fixesUnusedVars_toLocalTranslation (G : NaturalPolydiscChart p B N S₁) (r' : ℕ) : FixesUnusedVars (toLocalTranslation G r') := by
  intro i hi
  show expansionMap G r' (lambdaVar (p := p) C r' (Sum.inl i)) = torsorCoordRingToAway G r' (lambdaVar (p := p) C r' (Sum.inl i))
  rw [expansionMap_lambdaVar, variableImage, if_neg hi]

end NaturalChartTranslation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.NaturalChartTranslation in
theorem exists_localTranslation_fixesUnusedVars (p : ℕ) [Fact p.Prime] (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] :
    ExistsExpansionOfNaturalFixingUnits p n nB l r' S SB := by
  intro C CB B N S₁ _ G hN
  exact ⟨toLocalTranslation G r', isTauOfNaturalChart_toLocalTranslation G r', identityOnZeroSection_toLocalTranslation G r', fixesTorsorCoords_toLocalTranslation G r' hN, fixesUnusedVars_toLocalTranslation G r'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
