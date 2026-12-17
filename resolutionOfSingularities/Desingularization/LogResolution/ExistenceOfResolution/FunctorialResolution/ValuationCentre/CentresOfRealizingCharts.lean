import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.CentresOfRealizingCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.untiltNorm_lt_one_iff (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ a < 1 ↔ ¬ IsUnit a := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  constructor
  · rintro hlt ⟨u, rfl⟩
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ ((u⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) = 1 := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul Vp ξ hN hξ, Units.mul_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one Vp ξ hN hξ]
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_le_one Vp ξ hN hξ ((u⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ ((u⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2) hlt
    exact absurd h1 (ne_of_lt this)
  · intro hnu
    by_contra hge
    push Not at hge
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ 1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ a := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one Vp ξ hN hξ]; exact hge
    obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.exists_eq_mul_of_untiltRingNorm_le Vp ξ hN hξ 1 a hle
    exact hnu (IsUnit.of_mul_eq_one c hc.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.sectionValue_eq {X : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O}
    [IsLocalRing (WittVector p O ⧸ Ideal.span {ξ})]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤)
    (hx : g (IsLocalRing.closedPoint _) ∈ U) (f : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU f =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) ((Scheme.stalkClosedPointTo g).hom ((X.presheaf.germ U _ hx).hom f)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue
  congr 1
  change _ = (X.presheaf.germ U _ hx ≫ Scheme.stalkClosedPointTo g).hom f
  rw [Scheme.germ_stalkClosedPointTo]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.exists_section_representing_stalk {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc k K) (x : Uc) (a : (Uc : Scheme.{u}).presheaf.stalk x) :
    ∃ (U : X.Opens) (_ : U ≤ Uc) (hw : x.1 ∈ U) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (f : Γ(X, U)),
      M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen f ∧
        (IsUnit a ↔ IsUnit ((X.presheaf.germ U x.1 hw).hom f)) := by
  have : IsIso (Uc.ι.stalkMap x) := ((IsOpenImmersion.iff_isIso_stalkMap (f := Uc.ι)).mp inferInstance).2 x
  let b := (inv (Uc.ι.stalkMap x)).hom a
  have hab : (Uc.ι.stalkMap x).hom b = a := by
    change (inv (Uc.ι.stalkMap x) ≫ Uc.ι.stalkMap x).hom a = a
    rw [IsIso.inv_hom_id]; rfl
  obtain ⟨U', hxU', f', hb⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf (x := Uc.ι x) b
  have hxU : Uc.ι x ∈ U' ⊓ Uc := ⟨hxU', x.2⟩
  let f : Γ(X, U' ⊓ Uc) := (X.presheaf.map (homOfLE inf_le_left : U' ⊓ Uc ⟶ U').op).hom f'
  have hgb : (X.presheaf.germ (U' ⊓ Uc) (Uc.ι x) hxU).hom f = b := by
    rw [← hb]; exact TopCat.Presheaf.germ_res_apply X.presheaf _ _ hxU f'
  have hxι : x ∈ Uc.ι ⁻¹ᵁ (U' ⊓ Uc) := hxU
  have hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (U' ⊓ Uc) :=
    ((genericPoint_spec Uc).mem_open_set_iff (Uc.ι ⁻¹ᵁ (U' ⊓ Uc)).isOpen).mpr ⟨x, trivial, hxι⟩
  refine ⟨U' ⊓ Uc, inf_le_right, hxU, hgen, f, ?_, ?_⟩
  · have e := Scheme.Hom.germ_stalkMap_apply Uc.ι (U' ⊓ Uc) x hxU f
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToFunctionField_germ (S := (Uc : Scheme.{u})) hxι ((Uc.ι.app (U' ⊓ Uc)).hom f)
    calc M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom a)
        = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((Uc.ι.stalkMap x).hom ((X.presheaf.germ (U' ⊓ Uc) (Uc.ι x) hxU).hom f))) := by
          rw [hgb, hab]
      _ = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom (((Uc : Scheme.{u}).presheaf.germ (Uc.ι ⁻¹ᵁ (U' ⊓ Uc)) x hxU).hom
            ((Uc.ι.app (U' ⊓ Uc)).hom f))) := by rw [e]
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M (U' ⊓ Uc) hgen f := by rw [e2]; rfl
  · rw [← hab, ← hgb]
    constructor
    · intro h
      have := h.map (inv (Uc.ι.stalkMap x)).hom
      change IsUnit ((Uc.ι.stalkMap x ≫ inv (Uc.ι.stalkMap x)).hom _) at this
      rwa [IsIso.hom_inv_id] at this
    · intro h; exact h.map _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.centre_of_realizing_chart {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]
    {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart M P χ j) (w : X) (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (𝟙 X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w) :
    ∃ hw' : w ∈ Uc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point ⟨w, hw'⟩) := by
  obtain ⟨h, hi, hii⟩ := hR
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ P.dist
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := (Ideal.quotEquivOfEq h).symm.isLocalRing
  have : IsLocalHom (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom).hom :=
    ⟨fun a ha => (isUnit_map_iff (Ideal.quotEquivOfEq h) a).mp ha⟩
  set g := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j with hg
  have hg0 : g (IsLocalRing.closedPoint _) = w := by
    obtain ⟨P', hP', hcl⟩ := hw
    rw [Category.comp_id] at hP'
    subst hP'
    have e3 : g (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ})) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom)) (IsLocalRing.closedPoint _)) :=
      Scheme.Hom.comp_apply _ _ _
    rw [e3, Spec_closedPoint]
    exact hcl _ (IsLocalRing.isClosed_singleton_closedPoint _)
  have hw' : w ∈ Uc := by
    obtain ⟨U, hUc, hU, -, -⟩ := hii 1 P.R.one_mem
    have hmem : IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}) ∈ g ⁻¹ᵁ U := by
      rw [hU]; trivial
    exact hUc (hg0 ▸ hmem)
  subst hg0
  refine ⟨hw', ?_⟩
  have key : ∀ a : (Uc : Scheme.{u}).presheaf.stalk ⟨_, hw'⟩, ∃ hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M ⟨_, hw'⟩ a ∈ P.R,
      P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M ⟨_, hw'⟩ a) ≤ 1 ∧ (P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M ⟨_, hw'⟩ a) < 1 ↔ ¬ IsUnit a) := by
    intro a
    obtain ⟨U, hUc, hwU, hgen, f, hφ, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.exists_section_representing_stalk M ⟨_, hw'⟩ a
    have hU : g ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem g hwU
    obtain ⟨hm, hη⟩ := hi U hUc hU hgen f
    have hgK : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M ⟨_, hw'⟩ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen f := hφ
    rw [hgK]
    refine ⟨hm, ?_⟩
    have hv : P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen f) =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ ((Scheme.stalkClosedPointTo g).hom ((X.presheaf.germ U _ hwU).hom f)) : ℝ) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
      rw [dif_pos hm, hη, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.sectionValue_eq Vp g U hU hwU f, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap Vp P.ξ hN P.dist]
    rw [hv]
    refine ⟨by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_le_one Vp P.ξ hN P.dist _, ?_⟩
    have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.untiltNorm_lt_one_iff Vp P.dist ((Scheme.stalkClosedPointTo g).hom ((X.presheaf.germ U _ hwU).hom f))
    rw [isUnit_map_iff] at hlt
    rw [hu]
    exact_mod_cast hlt
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M).1 hf
    obtain ⟨hm, -⟩ := key a
    exact hm
  · intro f hf
    obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M).1 hf
    obtain ⟨-, h1, h2⟩ := key a
    refine ⟨h1, ?_⟩
    rw [h2]
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit (R := M.point ⟨_, hw'⟩) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint M ⟨_, hw'⟩ a)
    have e2 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint M ⟨_, hw'⟩ a : M.point ⟨_, hw'⟩) : Kf) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M ⟨_, hw'⟩ a := rfl
    rw [e2] at e1
    rw [e1, isUnit_map_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint M ⟨_, hw'⟩) a]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.CentresOfRealizingCharts
