import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.AffineValuationTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    ((I.comap f).support : Set X) = f ⁻¹' (I.support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

variable {p : ℕ} [Fact p.Prime] {s : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLocallyNoetherian_windowData (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : IsLocallyNoetherian X.V := by
  have := X.crs.2.1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
  exact LocallyOfFiniteType.isLocallyNoetherian X.str

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNoetherianRing_chartDomain (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hχ : χ.IsStrictWithColours X L γ) : IsNoetherianRing (χ.S ⧸ Ideal.span {χ.C.equation p}) := by
  obtain ⟨g, hg⟩ := hχ.2.2.1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
  let := g.toAlgebra
  have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ.S := hg
  have : IsNoetherianRing χ.S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ.S
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLocallyNoetherian_chartDomain (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hχ : χ.IsStrictWithColours X L γ) : IsLocallyNoetherian χ.Domain := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNoetherianRing_chartDomain X χ L γ hχ
  infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap {S S' : Type u} [CommRing S] [CommRing S'] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S')
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')})) : tb'.Vb.X ⟶ tb.Vb.X :=
  tb'.e.hom ≫ Spec.map (CommRingCat.ofHom φb) ≫ tb.e.inv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilt_point_comp_tiltMap {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {S S' : Type u} [CommRing S] [CommRing S']
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S') (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (τb' : (S' ⧸ Ideal.span {((p : ℕ) : S')}) →+* O) :
    tb'.point τb' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb = tb.point (τb'.comp φb) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_tiltMap {S S' : Type u} [CommRing S] [CommRing S'] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S')
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (h : Smooth (Spec.map (CommRingCat.ofHom φb))) : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap_preimage_color {S S' : Type u} [CommRing S] [CommRing S'] {n n' : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S')
    (L : Fin s → Finset (Fin n)) (L' : Fin s → Finset (Fin n')) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S')
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (hcol : ∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C' l)
    (m : Fin s) : tb'.colour C' L' m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb ⁻¹' tb.colour C L m := by
  ext y
  have key : tb.e.hom.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb).base y) =
      (Spec.map (CommRingCat.ofHom φb)).base (tb'.e.hom.base y) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap, ← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  show tb'.e.hom.base y ∈ (⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C' l) ↔
    tb.e.hom.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb).base y) ∈ (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C l)
  rw [key, ← hcol m]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.monomialValue_comp_logLift {O : Type u} [CommRing O] {S S' : Type u} [CommRing S] [CommRing S'] {n n' : ℕ}
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (τ : S' →+* O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ.comp Φ.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ * τ Φ.wπ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  have := congrArg τ Φ.hπ
  simp only [map_prod, map_pow, map_mul] at this
  simpa [RingHom.comp_apply] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isTiltPoint_comp_logLift {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {S S' : Type u} [CommRing S] [CommRing S'] {n n' : ℕ}
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (τ : S' →+* O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C' τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (τ.comp Φ.Φ) := by
  obtain ⟨u, hu⟩ := Φ.wπ_unit
  have hunit : IsUnit (τ Φ.wπ) := hu ▸ (u.map τ.toMonoidHom).isUnit
  have hv : Vp.v (τ Φ.wπ) = 1 := by
    obtain ⟨w, hw⟩ := hunit
    have h1 : Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 := Vp.le_one (w : O)
    have h3 := Vp.le_one ((w⁻¹ : Oˣ) : O)
    rw [← hw]
    by_contra hne
    have hlt : Vp.v (w : O) < 1 := lt_of_le_of_ne h2 hne
    have hlt2 : Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) < 1 :=
      mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt h3
    rw [h1] at hlt2
    exact lt_irrefl _ hlt2
  refine ⟨?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.monomialValue_comp_logLift]
    intro h0
    exact h.1 (hunit.mul_left_eq_zero.mp h0)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.monomialValue_comp_logLift, map_mul, hv, mul_one]
    exact h.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_gauge_comap {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S S' : Type u} [CommRing S] [CommRing S'] {n n' : ℕ}
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} {L : Fin s → Finset (Fin n)} {L' : Fin s → Finset (Fin n')}
    {tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S} {tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S'} (h : tb'.Vb.X ⟶ tb.Vb.X) (hh : Smooth h) {Jb : tb.Vb.X.IdealSheafData}
    (hsnc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (tb.colour C L) Jb) (hcol : ∀ m, tb'.colour C' L' m = h ⁻¹' tb.colour C L m)
    (ρ : Spec (CommRingCat.of O) ⟶ tb'.Vb.X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ C' L' tb' (Jb.comap h) Vp ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ C L tb Jb Vp (ρ ≫ h) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm
  exact Finset.prod_congr rfl (fun i _ => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.centerNorm_comap_of_smooth hT h hh hsnc hcol rfl Vp ρ i])

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltMaps
