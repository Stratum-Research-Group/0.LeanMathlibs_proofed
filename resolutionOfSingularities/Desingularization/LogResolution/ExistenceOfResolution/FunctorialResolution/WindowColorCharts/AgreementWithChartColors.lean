import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.CrossChartLinks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.SameDomainLinks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.UntiltPointsOfChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowIdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.AgreementWithChartColors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isCenter_of_ringEquiv {V W : Scheme.{u}} (ν : W ⟶ V) {R R' : Type u} [CommRing R] [CommRing R'] (e : R' ≃+* R)
    (P : Spec (CommRingCat.of R') ⟶ V) (Q : Spec (CommRingCat.of R) ⟶ V)
    (h : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ P = Q) (w : W) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν Q w) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν P w := by
  obtain ⟨Q', hQ', hQc⟩ := hQ
  let σ := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have hid : σ ≫ Spec.map (CommRingCat.ofHom e.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  refine ⟨σ ≫ Q', ?_, fun x hx => ?_⟩
  · rw [Category.assoc, hQ', ← h, ← Category.assoc, hid, Category.id_comp]
  · have hx' : IsClosed ({σ.base x} : Set _) := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isClosedMap_spec_ringEquiv e.symm _ hx
      rwa [Set.image_singleton] at this
    rw [Scheme.Hom.comp_apply, hQc _ hx']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isClosed_singleton_of_forall_specializes_of_t0Space {X : Type*} [TopologicalSpace X] [T0Space X] {x : X} (h : ∀ y, y ⤳ x) :
    IsClosed ({x} : Set X) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have h1 : x ⤳ y := specializes_iff_mem_closure.2 hy
  exact (h1.antisymm (h y)).eq.symm

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.untiltPoint_eq_of_sameDomain {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j j' : χ.S →+* WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ.C j j') :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.1.symm).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
  simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk]
  rw [Ideal.Quotient.eq]
  have := (Ideal.neg_mem_iff _).2 (h.2 s)
  rwa [neg_sub] at this

end

end

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_colors_agree_with_chart_colors_of (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ChartMapsPreserveUntiltPoints.{u} p)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.ChartOverSamePoints.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.WindowColorsAgreeWithChartColors.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν χ L γ hχ hoi tb Jb hAdm x hxr m hx
  obtain ⟨O, i1, i2, i3, Vp, hAC, hF, χ₁, L₁, γ₁, hχ₁, tb₁, Jb₁, hJb₁, j₁, τb₁, hj₁, hc₁, hcen, ρ₁, hρ₁, hcl₁⟩ := hx
  have hstr₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hχ₁
  obtain ⟨y, hsp, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ₁ X.π X.B hstr₁ j₁ hj₁
  have hycl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isClosed_singleton_of_forall_specializes_of_t0Space hsp
  have hy : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁).base y = ν.base x := by
    obtain ⟨P', hP', hPc⟩ := hcen
    rw [← hP', Scheme.Hom.comp_apply, hPc y hycl]
  have := hoi
  obtain ⟨j₂, hj₂, hsame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hF X.π X.B χ₁ hstr₁ j₁ hj₁ y hsp χ (hy ▸ hxr) hχ.2.2.2.2.1
  obtain ⟨χ', L', γ', j', hs', hj', ⟨Φ₂, φq₂, φb₂, a2, b2, c2, d2, e2, f2⟩, ⟨Φ₁, φq₁, φb₁, a1, b1, c1, d1, e1, f1⟩⟩ :=
    hU s X χ L γ hχ χ₁ L₁ γ₁ hχ₁ O Vp hAC hF j₂ j₁ hj₂ hj₁ hsame
  obtain ⟨tb'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.nonempty_tilt_of_strict_chart X χ' L' γ' hs'
  obtain ⟨τb', hc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_corresponding_tilt_point Vp hAC χ' j' hj'
  obtain ⟨hk₁, hck₁, -, -⟩ := (hO s X X (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X) χ₁ L₁ γ₁ hχ₁ χ' L' γ' hs' Φ₁ φq₁ φb₁ a1 b1 c1 d1).2
    O Vp hAC hF j' τb' hj' hc'
  obtain ⟨hk₂, hck₂, -, -⟩ := (hO s X X (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X) χ L γ hχ χ' L' γ' hs' Φ₂ φq₂ φb₂ a2 b2 c2 d2).2
    O Vp hAC hF j' τb' hj' hc'
  have L1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isSmoothLink_of_sameDomain hS X J Θ.D hJ χ₁ L₁ γ₁ hχ₁ tb₁ Jb₁ hJb₁ Vp hAC hF j₁ _ hj₁ hk₁ f1 τb₁ _ hc₁ hck₁
  have L2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isSmoothLink_across_charts hS hO X J Θ.D χ' L' γ' hs' tb' χ₁ L₁ γ₁ hχ₁ tb₁ Jb₁ hJb₁ Φ₁ φq₁ φb₁ a1 b1 c1 d1 e1
    χ L γ hχ tb Jb hAdm.1 Φ₂ φq₂ φb₂ a2 b2 c2 d2 e2 O Vp τb' hc'.1
  have hcol := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.color_eq_of_isSmoothLink hT L2 Θ.m m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.color_eq_of_isSmoothLink hT L1 Θ.m m ⟨ρ₁, hρ₁, hcl₁⟩)
  obtain ⟨hh, hsame'⟩ := hsame
  have hcen₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j₂) x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isCenter_of_ringEquiv ν (Ideal.quotEquivOfEq hh) _ _ hsame' x hcen
  have hcen' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ (j'.comp Φ₂.Φ)) x :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isCenter_of_ringEquiv ν _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.untiltPoint_eq_of_sameDomain χ j₂ _ f2) x hcen₂
  exact ⟨O, i1, i2, i3, Vp, hAC, hF, j'.comp Φ₂.Φ, τb'.comp φb₂, hk₂, hck₂, hcen', hcol⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.AgreementWithChartColors
