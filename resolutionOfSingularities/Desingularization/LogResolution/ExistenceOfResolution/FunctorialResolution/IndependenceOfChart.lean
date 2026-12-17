import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.TiltMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalIntegralClosureTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IndependenceOfChart
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.chart_norm_cross (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ChartMapsPreserveUntiltPoints.{u} p) {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ) (hs' : χ'.IsStrictWithColours X L' γ')
    (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ'.S)
    (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (γ₁ : Fin χ₁.n → ℕ) (hs₁ : χ₁.IsStrictWithColours X L₁ γ₁)
    (tb₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ₁.S) (Jb₁ : tb₁.Vb.X.IdealSheafData) (hJb₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ₁ L₁ tb₁ Jb₁)
    (Φ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₁.C χ'.C) (φq₁ : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (φb₁ : (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}))
    (a1 : φq₁.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ₁.Φ)
    (b1 : φb₁.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ₁.Φ)
    (c1 : χ'.c ≫ 𝟙 X.V = Spec.map (CommRingCat.ofHom φq₁) ≫ χ₁.c) (d1 : Smooth (Spec.map (CommRingCat.ofHom φb₁)))
    (e1 : ∀ m, (Spec.map (CommRingCat.ofHom φb₁)).base ⁻¹' (⋃ l ∈ L₁ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ₁.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l)
    (χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L₂ : Fin s → Finset (Fin χ₂.n)) (γ₂ : Fin χ₂.n → ℕ) (hs₂ : χ₂.IsStrictWithColours X L₂ γ₂)
    (tb₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ₂.S) (Jb₂ : tb₂.Vb.X.IdealSheafData) (hJb₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ₂ L₂ tb₂ Jb₂)
    (Φ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₂.C χ'.C) (φq₂ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (φb₂ : (χ₂.S ⧸ Ideal.span {((p : ℕ) : χ₂.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}))
    (a2 : φq₂.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ₂.Φ)
    (b2 : φb₂.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ₂.Φ)
    (c2 : χ'.c ≫ 𝟙 X.V = Spec.map (CommRingCat.ofHom φq₂) ≫ χ₂.c) (d2 : Smooth (Spec.map (CommRingCat.ofHom φb₂)))
    (e2 : ∀ m, (Spec.map (CommRingCat.ofHom φb₂)).base ⁻¹' (⋃ l ∈ L₂ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ₂.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (τb' : (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) →+* O) (ht' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ'.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) (i : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T tb₁.Vb (tb₁.colour χ₁.C L₁) Jb₁) i (tb₁.point (τb'.comp φb₁)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T tb₂.Vb (tb₂.colour χ₂.C L₂) Jb₂) i (tb₂.point (τb'.comp φb₂)) := by
  have sm₁ : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₁ φb₁) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.smooth_tiltMorphism tb' tb₁ φb₁ d1
  have sm₂ : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₂ φb₂) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.smooth_tiltMorphism tb' tb₂ φb₂ d2
  have P₁ := (hO s X X (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X) χ₁ L₁ γ₁ hs₁ χ' L' γ' hs' Φ₁ φq₁ φb₁ a1 b1 c1 d1).2
  have P₂ := (hO s X X (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X) χ₂ L₂ γ₂ hs₂ χ' L' γ' hs' Φ₂ φq₂ φb₂ a2 b2 c2 d2).2
  obtain ⟨xm, hxm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.exists_closed_point Vp
  have : IsDomain (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) := hs'.1
  have hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP (p := p) χ'.C ≠ 0 := fun h => ht'.1 (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomial_eval_residue, h, map_zero])
  obtain ⟨U, hζU, hU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.tilt_valuation_criterion_of_local_test (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.local_valuative_integral_closure_test p) tb'.Vb
    (Jb₁.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₁ φb₁)) (Jb₂.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₂ φb₂))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.integrally_closed_ideal_sheaf_smooth_pullback p tb₁.Vb tb'.Vb _ sm₁ Jb₁ hJb₁.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.integrally_closed_ideal_sheaf_smooth_pullback p tb₂.Vb tb'.Vb _ sm₂ Jb₂ hJb₂.1)
    ((tb'.point τb').base xm) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialZeroLocus χ'.C tb') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isClosed_monomialZeroLocus _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_monomialZeroLocus _ _ hf) (by
      intro O₁ _ _ _ V₁ hac₁ hsf₁ σ hσ hZ
      obtain ⟨τσ, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.exists_residue_hom_of_point tb' σ
      have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tilt_point_of_closed_point χ'.C tb' Vp τb' ht' xm hxm V₁ τσ hσ hZ
      obtain ⟨k, hk, hkc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint V₁ χ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τσ) ht
      obtain ⟨hk₁, hkc₁, hn₁, -⟩ := P₁ O₁ V₁ hac₁ hsf₁ k τσ hk hkc
      obtain ⟨hk₂, hkc₂, hn₂, -⟩ := P₂ O₁ V₁ hac₁ hsf₁ k τσ hk hkc
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.point_comp_tiltMorphism, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.point_comp_tiltMorphism,
        hJb₁.2.2 O₁ V₁ hac₁ hsf₁ _ _ hk₁ hkc₁, hJb₂.2.2 O₁ V₁ hac₁ hsf₁ _ _ hk₂ hkc₂, ← hn₁ J, ← hn₂ J])
  obtain ⟨W, hW, hζW, hWU⟩ : ∃ W : tb'.Vb.X.Opens, W ∈ tb'.Vb.X.affineOpens ∧ (tb'.point τb').base xm ∈ W ∧ W ≤ U :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp tb'.Vb.X.isBasis_affineOpens) hζU
  have sw₁ : Smooth (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₁ φb₁) := inferInstance
  have sw₂ : Smooth (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₂ φb₂) := inferInstance
  let R'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.varietyOfAffineOpen tb'.Vb ⟨W, hW⟩
  let ρ'' : Spec (CommRingCat.of O) ⟶ W := IsOpenImmersion.lift W.ι (tb'.point τb')
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.range_subset_of_closed_points_mem _ W (fun x hx => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.closed_point_unique Vp x xm hx hxm) ▸ hζW))
  have hfac : ρ'' ≫ W.ι = tb'.point τb' := IsOpenImmersion.lift_fac _ _ _
  have k₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.center_norm_smooth_pullback p s T hT tb₁.Vb R'' (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₁ φb₁) sw₁
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.hom_to_spec_prime_field_ext _ _) (tb₁.colour χ₁.C L₁) Jb₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.sncInput_of_tilt_ideal hS X χ₁ L₁ γ₁ hs₁ tb₁ J D Jb₁ hJb₁) O Vp ρ'' i
  have k₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.center_norm_smooth_pullback p s T hT tb₂.Vb R'' (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₂ φb₂) sw₂
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.hom_to_spec_prime_field_ext _ _) (tb₂.colour χ₂.C L₂) Jb₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.sncInput_of_tilt_ideal hS X χ₂ L₂ γ₂ hs₂ tb₂ J D Jb₂ hJb₂) O Vp ρ'' i
  have ecol : (fun n => (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₁ φb₁) ⁻¹' tb₁.colour χ₁.C L₁ n) =
      (fun n => (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₂ φb₂) ⁻¹' tb₂.colour χ₂.C L₂ n) := by
    funext n
    ext x
    have h1 := Set.ext_iff.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.preimage_column_tiltMorphism tb' tb₁ φb₁ χ₁.C χ'.C L₁ L' e1 n) (W.ι.base x)
    have h2 := Set.ext_iff.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.preimage_column_tiltMorphism tb' tb₂ φb₂ χ₂.C χ'.C L₂ L' e2 n) (W.ι.base x)
    exact h1.trans h2.symm
  have eid : Jb₁.comap (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₁ φb₁) = Jb₂.comap (W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₂ φb₂) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.comap_opens_ι_eq_of_affine_eq _ _ U hU W hWU
  have q₁ : ρ'' ≫ W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₁ φb₁ = tb₁.point (τb'.comp φb₁) := by
    rw [← Category.assoc, hfac, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.point_comp_tiltMorphism]
  have q₂ : ρ'' ≫ W.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb₂ φb₂ = tb₂.point (τb'.comp φb₂) := by
    rw [← Category.assoc, hfac, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.point_comp_tiltMorphism]
  rw [← q₁, ← q₂]
  exact k₁.symm.trans ((congrArg₂ (fun B I => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T R'' B I) i ρ'') ecol eid).trans k₂)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tilt_ideal_chart_independent (p : ℕ) [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerNormsConstantOnBalls.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ChartMapsPreserveUntiltPoints.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.ChartOverSamePoints.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.CenterNormChartIndependent.{u} p := by
  intro s T hT X J D _ hJ O _ _ _ Vp hac hsf χ₁ L₁ γ₁ hs₁ tb₁ Jb₁ hJb₁ χ₂ L₂ γ₂ hs₂ tb₂ Jb₂ hJb₂ j₁ j₂ τb₁ τb₂
    hj₁ hj₂ hsame hc₁ hc₂ i
  obtain ⟨χ', L', γ', j', hs', hj', ⟨Φ₁, φq₁, φb₁, a1, b1, c1, d1, e1, f1⟩, ⟨Φ₂, φq₂, φb₂, a2, b2, c2, d2, e2, f2⟩⟩ :=
    hU s X χ₁ L₁ γ₁ hs₁ χ₂ L₂ γ₂ hs₂ O Vp hac hsf j₁ j₂ hj₁ hj₂ hsame
  obtain ⟨tb'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.nonempty_tilt_of_strict_chart X χ' L' γ' hs'
  obtain ⟨τb', hc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_corresponding_tilt_point Vp hac χ' j' hj'
  obtain ⟨hk₁, hck₁, -, -⟩ := (hO s X X (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X) χ₁ L₁ γ₁ hs₁ χ' L' γ' hs' Φ₁ φq₁ φb₁ a1 b1 c1 d1).2
    O Vp hac hsf j' τb' hj' hc'
  obtain ⟨hk₂, hck₂, -, -⟩ := (hO s X X (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X) χ₂ L₂ γ₂ hs₂ χ' L' γ' hs' Φ₂ φq₂ φb₂ a2 b2 c2 d2).2
    O Vp hac hsf j' τb' hj' hc'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.chart_norm_eq_of_same_domain hB hS T hT X J D hJ χ₁ L₁ γ₁ hs₁ tb₁ Jb₁ hJb₁ Vp hac hsf j₁ _ hj₁ hk₁ f1 τb₁ _ hc₁ hck₁ i,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.chart_norm_eq_of_same_domain hB hS T hT X J D hJ χ₂ L₂ γ₂ hs₂ tb₂ Jb₂ hJb₂ Vp hac hsf j₂ _ hj₂ hk₂ f2 τb₂ _ hc₂ hck₂ i]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.chart_norm_cross hS hO T hT X J D χ' L' γ' hs' tb' χ₁ L₁ γ₁ hs₁ tb₁ Jb₁ hJb₁ Φ₁ φq₁ φb₁ a1 b1 c1 d1 e1
    χ₂ L₂ γ₂ hs₂ tb₂ Jb₂ hJb₂ Φ₂ φq₂ φb₂ a2 b2 c2 d2 e2 O Vp τb' hc'.1 i

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IndependenceOfChart
