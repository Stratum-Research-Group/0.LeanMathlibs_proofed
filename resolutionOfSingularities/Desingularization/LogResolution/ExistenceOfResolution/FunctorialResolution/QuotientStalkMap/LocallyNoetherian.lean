import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.SupportInZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterNonvanishing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.DomainStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.CenterIdealSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.SupportOperations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.WeightIdealSupport
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.LocallyNoetherian
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isField_stalk_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (h : IsField (X.presheaf.stalk x)) : IsField (Y.presheaf.stalk (f.base x)) :=
  MulEquiv.isField h (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.toMulEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.eq_of_specializes_of_isField {X : Scheme.{u}} {w w' : X} (h : IsField (X.presheaf.stalk w)) (hw : w' ⤳ w) :
    w' = w := by
  have hr : w' ∈ Set.range (X.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]
    exact hw
  obtain ⟨pt, rfl⟩ := hr
  have hm := (IsLocalRing.isField_iff_maximalIdeal_eq).mp h
  have hpt : pt = IsLocalRing.closedPoint (X.presheaf.stalk w) := by
    apply PrimeSpectrum.ext
    show pt.asIdeal = IsLocalRing.maximalIdeal _
    rw [hm]
    apply le_antisymm _ bot_le
    rw [← hm]
    exact IsLocalRing.le_maximalIdeal pt.isPrime.ne_top
  rw [hpt, Scheme.fromSpecStalk_closedPoint]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isField_stalk_of_generic {X : Scheme.{u}} (hN : ∀ y : X, IsDomain (X.presheaf.stalk y)) {y : X}
    (h : ∀ y' : X, y' ⤳ y → y' = y) : IsField (X.presheaf.stalk y) := by
  have hR : IsReduced X := by
    have : ∀ z : X, _root_.IsReduced (X.presheaf.stalk z) := fun z => by
      have := hN z
      infer_instance
    exact isReduced_of_isReduced_stalk (X := X)
  have hZ := irreducibleComponent_mem_irreducibleComponents y
  have hZc := isClosed_of_mem_irreducibleComponents _ hZ
  have hI : IsIrreducible (irreducibleComponent y) := isIrreducible_irreducibleComponent
  have hg := hI.isGenericPoint_genericPoint hZc
  have hsp : hI.genericPoint ⤳ y := hg.specializes mem_irreducibleComponent
  have he := h _ hsp
  have hcl : closure {y} ∈ irreducibleComponents X := by
    have e : closure {hI.genericPoint} = irreducibleComponent y := hg
    rw [he] at e
    rw [e]
    exact hZ
  exact isField_stalk_of_closure_mem_irreducibleComponents X _ hcl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.injective_of_isField {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S)
    (h : IsField R) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  obtain ⟨b, hb⟩ := h.mul_inv_cancel hne
  have := congrArg f hb
  rw [map_mul, ha, zero_mul, map_one] at this
  exact zero_ne_one this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_subscheme {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) :
    IsLocallyNoetherian Er.I.subscheme := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have := Er.lft
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (Er.I.subschemeι ≫ Er.s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_of_isNormalizedBlowup {V W : Scheme.{u}} [IsLocallyNoetherian V] {K : V.IdealSheafData}
    {ν : W ⟶ V} (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) : IsLocallyNoetherian W := by
  obtain ⟨B, b, ν', hb, hνb, hfin, -⟩ := hν
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : LocallyOfFiniteType ν := by
    rw [← hνb]
    infer_instance
  exact LocallyOfFiniteType.isLocallyNoetherian ν

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.support_centerIdeal_subset_zeroLocus {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents}
    {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} (hFl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) :
    ((D.pushforwardWeightedIdeal δ).support : Set D.Nu) ⊆
      (D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
  obtain ⟨hqcN, hqcφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.descent_maps_quasiCompact Tr hTr κ δ E D hFl hD
  have hsq : D.φ ≫ D.ν ≫ D.Er.I.subschemeι = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := hD.2.2.2.2.2.2.1
  have hZb : IsClosed (D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) := Scheme.zeroLocus_isClosed _ _
  have hSN : IsClosed ((D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) :=
    hZb.preimage (D.ν ≫ D.Er.I.subschemeι).base.hom.continuous
  have hF : (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} =
      D.φ.base ⁻¹' ((D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) := by
    rw [← hsq]
    rfl
  have hJp : ((D.pushforwardProductIdeal δ).support : Set D.Nu) ⊆
      (D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_map_subset _ _ hSN (by rw [← hF]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_centerIdealProduct_subset hD))
  have hA : ((((D.pushforwardProductIdeal δ).comap D.φ) ^ δ.eJ * D.weightIdealProduct).support : Set D.U.Ifff.subscheme) ⊆
      D.φ.base ⁻¹' ((D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_mul_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ hJp)) (by rw [← hF]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_weightIdealProduct_subset hD)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_map_subset _ _ hSN hA

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.LocallyNoetherian
