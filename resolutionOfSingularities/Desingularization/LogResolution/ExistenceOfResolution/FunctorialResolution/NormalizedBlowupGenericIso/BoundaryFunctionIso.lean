import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NowhereDenseSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isIso_restrict_basicOpen_boundaryFunction {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {N : Scheme.{u}} {ν : N ⟶ Er.I.subscheme} (h6 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) :
    IsIso (ν ∣_ Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T')) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_lifted_fiber_subscheme Er
  let O : Er.I.subscheme.Opens := Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T')
  have hOT : ∀ x ∈ O, Er.I.subschemeι x ∈ Er.EE.basicOpen Er.T' := by
    intro x hx
    have : x ∈ Er.I.subschemeι ⁻¹ᵁ Er.EE.basicOpen Er.T' := by
      rw [Scheme.preimage_basicOpen_top]; exact hx
    exact this
  have hOreg : ∀ x : O, IsRegularLocalRing ((O : Scheme.{u}).presheaf.stalk x) := by
    intro x
    have hx : Er.I.subschemeι x.1 ∉ Er.EE.zeroLocus (U := ⊤) {Er.T'} := by
      rw [Scheme.zeroLocus_singleton]
      simpa using hOT _ x.2
    have : IsRegularLocalRing (Er.I.subscheme.presheaf.stalk x.1) := Er.regOff _ hx
    exact IsRegularLocalRing.of_ringEquiv (O.stalkIso x).symm.commRingCatIsoToRingEquiv
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O := fun x => by
    have := hOreg x
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  have hO : ∀ x ∈ O, x ∉ ((⊤ : Er.I.subscheme.IdealSheafData).support : Set Er.I.subscheme) := by
    intro x _ hs
    rw [Scheme.IdealSheafData.support_top] at hs
    exact hs
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal h6 O hOn hO

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.normalization_mono_of_char_ne_zero {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {N : Scheme.{u}} {ν : N ⟶ Er.I.subscheme} (h6 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤)
    {Y : Scheme.{u}} [IsReduced Y] (hp : ∀ y : Y, ((p : ℕ) : Y.presheaf.stalk y) ≠ 0) (a b : Y ⟶ N)
    (hab' : a ≫ ν = b ≫ ν) : a = b := by
  obtain ⟨-, -, hsep, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal h6
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp Er.p_mem
  have hne : ∀ y : Y, Y.presheaf.germ ⊤ y trivial ((a ≫ ν ≫ Er.I.subschemeι).appTop Er.T') ≠ 0 := by
    intro y hy
    apply hp y
    have := congrArg (fun s => Y.presheaf.germ ⊤ y trivial ((a ≫ ν ≫ Er.I.subschemeι).appTop s)) hc
    simp only [map_mul, map_pow, map_natCast] at this
    rw [← this, hy, zero_pow (by have := Er.r0_pos; omega), zero_mul, mul_zero]
  let Y1 := Y.basicOpen ((a ≫ ν ≫ Er.I.subschemeι).appTop Er.T')
  have hd : Dense (Y1 : Set Y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.dense_basicOpen_of_germ_ne_zero _ hne
  have : IsDominant Y1.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  refine ext_of_isDominant_of_isSeparated ν hab' Y1.ι ?_
  let O := Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T')
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isIso_restrict_basicOpen_boundaryFunction (Er := Er) h6
  have hpre : ∀ c' : Y ⟶ N, c' ≫ ν = a ≫ ν → c' ⁻¹ᵁ (ν ⁻¹ᵁ O) = Y1 := by
    intro c' hc'
    rw [← Scheme.Hom.comp_preimage, hc', Scheme.preimage_basicOpen_top]
    simp only [Y1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have ha := hpre a rfl
  have hb := hpre b hab'.symm
  have hm : Mono ((ν ⁻¹ᵁ O).ι ≫ ν) := by
    rw [← morphismRestrict_ι]; infer_instance
  have hr : a.resLE (ν ⁻¹ᵁ O) Y1 ha.ge = b.resLE (ν ⁻¹ᵁ O) Y1 hb.ge := by
    rw [← cancel_mono ((ν ⁻¹ᵁ O).ι ≫ ν), Scheme.Hom.resLE_comp_ι_assoc,
      Scheme.Hom.resLE_comp_ι_assoc, hab']
  calc Y1.ι ≫ a = a.resLE (ν ⁻¹ᵁ O) Y1 ha.ge ≫ (ν ⁻¹ᵁ O).ι := (Scheme.Hom.resLE_comp_ι _ _).symm
    _ = b.resLE (ν ⁻¹ᵁ O) Y1 hb.ge ≫ (ν ⁻¹ᵁ O).ι := by rw [hr]
    _ = Y1.ι ≫ b := Scheme.Hom.resLE_comp_ι _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isReduced_and_char_ne_zero_of_flat (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hFl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsFlatAlongDescent.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr)
    {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D) :
    IsReduced D.U.Ifff.subscheme ∧
      ∀ y : D.U.Ifff.subscheme, ((p : ℕ) : D.U.Ifff.subscheme.presheaf.stalk y) ≠ 0 := by
  have h0' := h0
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h0'
  obtain ⟨-, hreg, -⟩ := hRS Tr hTr κ D.Er D.U h2 h3 h4 h5
  have : ∀ x : D.U.Ifff.subscheme, IsDomain (D.U.Ifff.subscheme.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (D.U.Ifff.subscheme.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  have : Flat ((D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) ≫ D.Er.s) := hFl Tr hTr κ E hE hA D h0
  exact ⟨isReduced_of_isReduced_stalk _,
    fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat p ((D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) ≫ D.Er.s) y⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
