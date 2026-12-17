import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ClosedPointsUnderEquivalence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAtGenericPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftsToOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.RealPointsAndSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.StalksToIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.UniquenessOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.Domination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkToSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupport
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftToCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_stalkSpecializes {S : Scheme.{u}} [IsIntegral S] {x y : S} (h : x ⤳ y) (a : S.presheaf.stalk y) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.stalkSpecializes h).hom a) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom a := by
  rw [← CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField, TopCat.Presheaf.stalkSpecializes_comp]

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (w : S) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ S :=
  Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc)) ≫ S.fromSpecStalk w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_closedPoint {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})] (w : S) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter M P w hc).base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})) = w := by
  have : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) :=
    inferInstanceAs (IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}))
  have hloc : IsLocalHom (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc)).hom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isLocalHom_stalkToIntegers M P w hc
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.specMap_comp_fromSpecStalk_closedPoint (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_dominatesAt {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})] (w : S) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt M P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter M P w hc) := by
  have : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) :=
    inferInstanceAs (IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}))
  have hloc : IsLocalHom (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc)).hom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isLocalHom_stalkToIntegers M P w hc
  intro a
  obtain ⟨U, hxU, s, rfl⟩ := S.presheaf.exists_germ_eq a
  have hwU : w ∈ U := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_closedPoint M P w hc
    rw [← this]; exact hxU
  have k := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc)) U hxU
  have k2 := congrArg (fun φ => (CommRingCat.Hom.hom φ) s) k
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k2
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq M hxU hwU s
  have hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom ((S.presheaf.germ U w hwU).hom s)) ∈ P.R := hc.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_point M w _)
  refine ⟨e ▸ hm, ?_⟩
  refine ((congrArg P.η (Subtype.ext e)).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers_spec M P w hc _ hm).symm).trans ?_
  exact congrArg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)) k2.symm

end

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]

private theorem uCentre_down' {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {R R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R := by
  refine ⟨le_trans hd.1 hP.1, fun f hf => ?_⟩
  obtain ⟨hle, hiff⟩ := hP.2 f (hd.1 hf)
  refine ⟨hle, hiff.trans ⟨fun h hu => ?_, fun h hu => ?_⟩⟩
  · exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · exact (hd.2 ⟨hf, h⟩).2 hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_comp {V W : Scheme.{u}} (ν : W ⟶ V) (Uc : V.Opens) [IsIntegral Uc] [IsIntegral (ν ⁻¹ᵁ Uc)]
    (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ν ⁻¹ᵁ Uc) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MV MW (ν ∣_ Uc)) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u})) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt MV P gU)
    (w : (ν ⁻¹ᵁ Uc : Scheme.{u})) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (MW.point w)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter MW P w hc ≫ (ν ∣_ Uc) = gU := by
  have : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) :=
    inferInstanceAs (IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}))
  have hy : (ν ∣_ Uc).base w = gU.base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.center_unique MV P (uCentre_down' hc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominates_of_compatible MV MW _ hC w)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.uCentre_of_dominatesAt MV P gU hD)
  have hloc' : IsLocalHom (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers MW P w hc)).hom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isLocalHom_stalkToIntegers MW P w hc
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter
  rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
  conv_rhs => rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk gU]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_fromSpecStalk_eq P hy
  intro U hU s
  have hU' : gU.base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ U := hy ▸ hU
  obtain ⟨hm', e'⟩ := hD ((Uc.toScheme.presheaf.germ U _ hU').hom s)
  have hmem : MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom (((ν ∣_ Uc).stalkMap w).hom ((Uc.toScheme.presheaf.germ U _ hU).hom s))) ∈
      MW.point w := Algebra.subset_adjoin ⟨_, rfl⟩
  have hmW := hc.1 hmem
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers_spec MW P w hc _ hmW
  change algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers MW P w hc (((ν ∣_ Uc).stalkMap w).hom
    ((Uc.toScheme.presheaf.germ U _ hU).hom s))) = _
  rw [e1]
  refine Eq.trans ?_ e'
  apply congrArg P.η
  apply Subtype.ext
  change MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom (((ν ∣_ Uc).stalkMap w).hom ((Uc.toScheme.presheaf.germ U _ hU).hom s))) =
    MV.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom ((Uc.toScheme.presheaf.germ U _ hU').hom s))
  rw [hC w, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq_genericPoint, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq_genericPoint]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.lift_unique {V W : Scheme.{u}} (ν : W ⟶ V) (Uc : V.Opens) [IsIntegral Uc] [IsIntegral (ν ⁻¹ᵁ Uc)]
    (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ν ⁻¹ᵁ Uc) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MV MW (ν ∣_ Uc)) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (hdom : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}))
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u})) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt MV P gU)
    (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAt MV P gU) (w : (ν ⁻¹ᵁ Uc : Scheme.{u})) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (MW.point w))
    (h : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (ν ⁻¹ᵁ Uc : Scheme.{u}))
    (hfac : h ≫ (ν ∣_ Uc) = gU) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt MW P h ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAt MW P h ∧ h.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})) = w := by
  have hL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_comp ν Uc MV MW hC P gU hD w hc
  subst hfac
  have : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) :=
    inferInstanceAs (IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}))
  let e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain (WittVector p O ⧸ Ideal.span {P.ξ})
  have d1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.valuationRing_dominates_genericPoint MW P hdom _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_dominatesAt MW P w hc)
  have d2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominates_valuationRing_genericPoint MV P hdom _ hD hF
  have d3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominates_of_compatible MV MW (ν ∣_ Uc) hC (h.base e)
  have hLe : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter MW P w hc ≫ (ν ∣_ Uc)).base e = (h ≫ (ν ∣_ Uc)).base e := by rw [hL]
  have d2' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (MV.point ((ν ∣_ Uc).base (h.base e))) P.R := d2
  have d4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (MW.point (h.base e)) (MW.point ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter MW P w hc).base e)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.LocalPoints.dominates_trans d3 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.LocalPoints.dominates_trans d2' d1)
  have heq : h.base e = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter MW P w hc).base e :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.dominatesUniquePoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf _ MW (MW.point (h.base e)) _ _
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.pointIsLocal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf _ MW _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.LocalPoints.dominates_refl _) d4
  have hsp : h.base e ⤳ h.base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) :=
    (IsLocalRing.specializes_closedPoint (R := WittVector p O ⧸ Ideal.span {P.ξ}) _).map h.continuous
  have mem : ∀ a : (ν ⁻¹ᵁ Uc : Scheme.{u}).presheaf.stalk
      (h.base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})))),
      MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom a) ∈ P.R := by
    intro a
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_stalkSpecializes hsp]
    apply d1.1
    rw [← heq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_point MW _ _
  have hDh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt MW P h := by
    intro a
    refine ⟨mem a, ?_⟩
    obtain ⟨a1, c1, hc1, hmac⟩ := hF _ (mem a)
    obtain ⟨hma1, ea1⟩ := hD a1
    obtain ⟨hmc1, ec1⟩ := hD c1
    have hrel : a * ((ν ∣_ Uc).stalkMap _).hom c1 = ((ν ∣_ Uc).stalkMap _).hom a1 := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField_injective MW
      rw [map_mul]
      exact (congrArg (fun t => MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom a) * t) (hC _ c1)).trans (hmac.trans (hC _ a1).symm)
    have hσ := congrArg (Scheme.stalkClosedPointTo h).hom hrel
    rw [map_mul] at hσ
    have hcomp := Scheme.stalkClosedPointTo_comp h (ν ∣_ Uc)
    have ec : (Scheme.stalkClosedPointTo h).hom (((ν ∣_ Uc).stalkMap _).hom c1) =
        (Scheme.stalkClosedPointTo (h ≫ (ν ∣_ Uc))).hom c1 := by rw [hcomp]; rfl
    have ea : (Scheme.stalkClosedPointTo h).hom (((ν ∣_ Uc).stalkMap _).hom a1) =
        (Scheme.stalkClosedPointTo (h ≫ (ν ∣_ Uc))).hom a1 := by rw [hcomp]; rfl
    have hσ' := (congrArg (fun t => (Scheme.stalkClosedPointTo h).hom a * t) ec.symm).trans (hσ.trans ea)
    have hne : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) ((Scheme.stalkClosedPointTo (h ≫ (ν ∣_ Uc))).hom c1) ≠ 0 :=
      fun h0 => hc1 ((map_eq_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective P)).mp h0)
    have hprod : (⟨_, hma1⟩ : P.R) = ⟨_, mem a⟩ * ⟨_, hmc1⟩ := Subtype.ext hmac.symm
    apply mul_right_cancel₀ hne
    rw [← map_mul, hσ', ← ea1, ← ec1, hprod, map_mul]
  refine ⟨hDh, fun m hm => ?_, ?_⟩
  · obtain ⟨a1, c1, hc1, hmac⟩ := hF m hm
    refine ⟨((ν ∣_ Uc).stalkMap _).hom a1, ((ν ∣_ Uc).stalkMap _).hom c1, ?_, ?_⟩
    · have hcomp := Scheme.stalkClosedPointTo_comp h (ν ∣_ Uc)
      have ec : (Scheme.stalkClosedPointTo h).hom (((ν ∣_ Uc).stalkMap _).hom c1) =
          (Scheme.stalkClosedPointTo (h ≫ (ν ∣_ Uc))).hom c1 := by rw [hcomp]; rfl
      rw [ec]; exact hc1
    · exact (congrArg (fun t => m * t) (hC _ c1)).trans (hmac.trans (hC _ a1).symm)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.center_unique MW P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.uCentre_of_dominatesAt MW P h hDh) hc

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.center_lift (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CenterLifts.{u} p := by
  intro V W ν Uc _ _ Kf _ _ _ MV MW hC O _ _ _ Vp _ P g hR w hc
  have hloc : IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ P.dist
  have hdom : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P.ξ P.dist).2.1
  have hgU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen_comp hR
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominatesAt_of_isRealPoint hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR) hgU
  have hR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint MV P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR ≫ Uc.ι) := by rw [hgU]; exact hR
  have hF := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.fractionsAt_of_isRealPoint MV P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR) hR'
  have hL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_comp ν Uc MV MW hC P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR) hD w hc
  refine ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter MW P w hc ≫ (ν ⁻¹ᵁ Uc).ι, ?_, fun x hx => ?_⟩, fun g' hg' => ?_⟩
  · rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hL, hgU]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.eq_closedPoint_of_isClosed x hx]
    exact congrArg (ν ⁻¹ᵁ Uc).ι.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToCenter_closedPoint MW P w hc)
  · have hrange : Set.range g'.base ⊆ Set.range (ν ⁻¹ᵁ Uc).ι.base := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      show ν.base (g'.base x) ∈ Uc
      have : ν.base (g'.base x) = g.base x := by rw [← Scheme.Hom.comp_apply, hg']
      rw [this]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_isRealPoint hR x
    let h := IsOpenImmersion.lift (ν ⁻¹ᵁ Uc).ι g' hrange
    have hh : h ≫ (ν ⁻¹ᵁ Uc).ι = g' := IsOpenImmersion.lift_fac _ _ _
    have hfac : h ≫ (ν ∣_ Uc) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR := by
      rw [← cancel_mono Uc.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hh, hg', hgU]
    obtain ⟨hDh, hFh, hcl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.lift_unique ν Uc MV MW hC P hdom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR) hD hF w hc h hfac
    refine ⟨hh ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isRealPoint_of_dominatesAt_fractionsAt MW P h hDh hFh, fun x hx => ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.eq_closedPoint_of_isClosed x hx, ← hh]
    exact congrArg (ν ⁻¹ᵁ Uc).ι.base hcl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftToCenter
