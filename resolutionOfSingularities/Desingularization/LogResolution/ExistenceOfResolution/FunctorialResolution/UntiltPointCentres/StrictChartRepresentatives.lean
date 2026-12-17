import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.MovesThroughChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.BaseChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentreInSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartPointLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.StrictChartRepresentatives
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_strict_chart_representative {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (Uc : X.V.Opens) [IsIntegral Uc]
    {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ j) :
    ∃ (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L₀ : Fin s → Finset (Fin χ₀.n)) (γ₀ : Fin χ₀.n → ℕ) (j₀ : χ₀.S →+* WittVector p O),
      χ₀.IsStrictWithColours X L₀ γ₀ ∧ IsOpenImmersion χ₀.c ∧ Set.range χ₀.c.base ⊆ (Uc : Set X.V) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₀ j₀ ∧
      ∃ h₀ : Ideal.span {j₀ (χ₀.C.equation p)} = Ideal.span {P.ξ},
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h₀).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₀ j₀ =
          Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hP.1).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ₀ j₀ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
  set g := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hP.1).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j with hgdef
  have hg : g = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hP.1)) ≫ χ.c := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotEquiv_comp_untiltPoint_eq χ j hP.1
  have hxZ : g.base (IsLocalRing.closedPoint _) ∈ X.π.support := by
    rw [hg]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_map_mem_support_iff X.π χ hχ.2.2.2.2.1 j hP.1 _).2 ?_
    show _ ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.not_isUnit_monomial_image Vp χ j hj hP.1 P.dist
  have hxU : g.base (IsLocalRing.closedPoint _) ∈ Uc := by
    obtain ⟨U, hUle, hU, -, -⟩ := hP.2.2 1 P.R.one_mem
    have : IsLocalRing.closedPoint _ ∈ g ⁻¹ᵁ U := by rw [hU]; trivial
    exact hUle this
  have hgen : ∀ y : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})),
      (y : PrimeSpectrum _).asIdeal = ⊥ → g.base y ∉ X.π.support := by
    intro y hy h1
    rw [hg] at h1
    have h3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_map_mem_support_iff X.π χ hχ.2.2.2.2.1 j hP.1 y).1 h1
    rw [hy, Ideal.mem_bot] at h3
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.monomial_image_ne_zero Vp χ j hj hP.1 P.dist h3
  obtain ⟨χ₀, L₀, γ₀, hχ₀, hoi₀, hxr, hr⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point p) s X Uc _ hxU hxZ
  have := hoi₀
  obtain ⟨j₀, hj₀, h₀, heq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chartPoint_lift Vp hAC hSF X.π χ₀ hχ₀.2.2.2.2.1 P.ξ P.dist g
    ⟨_, fun z => IsLocalRing.specializes_closedPoint z, hxr, hxZ⟩ hgen
  exact ⟨χ₀, L₀, γ₀, j₀, hχ₀, hoi₀, hr, hj₀, h₀, heq, h₀, by rw [heq]; exact hP.2⟩

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.spec_map_quotEquivOfEq_symm_comp {R : Type u} [CommRing R] {I J : Ideal R} (h : I = J) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) = 𝟙 _ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp h h.symm]
  have : CommRingCat.ofHom (Ideal.quotEquivOfEq (h.trans h.symm)).toRingHom = 𝟙 _ := by
    ext x
    rfl
  rw [this, Spec.map_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.untiltPoint_eq_of_comp_eq {V : Scheme.{u}} {ξ : WittVector p O} (χ χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (j₀ : χ₀.S →+* WittVector p O) (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ})
    (h₀ : Ideal.span {j₀ (χ₀.C.equation p)} = Ideal.span {ξ})
    (heq : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h₀).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₀ j₀ =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (h₀.trans h.symm)).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₀ j₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp h₀ h.symm, Category.assoc, heq, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.spec_map_quotEquivOfEq_symm_comp h,
    Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.imagePoint_transfer {V Y : Scheme.{u}} (ρ : V ⟶ Y) (χ χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (j₀ : χ₀.S →+* WittVector p O) (e : Ideal.span {j₀ (χ₀.C.equation p)} = Ideal.span {j (χ.C.equation p)})
    (hu : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₀ j₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)
    (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (jB : χB.S →+* WittVector p O) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ₀ j₀ χB jB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB := by
  obtain ⟨hh, hc⟩ := hI
  refine ⟨e.symm.trans hh, ?_⟩
  rw [← hu, ← Category.assoc, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp e (e.symm.trans hh),
    Category.assoc]
  exact hc

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.StrictChartRepresentatives
