import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IndependenceOfChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.CoordinateShifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.SameDomainLinks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isSmoothLink_of_ball {s n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (hdom : IsDomain (S ⧸ Ideal.span {((p : ℕ) : S)}))
    (γ : Fin n → ℕ) (hγ : ∀ l ∈ C.xs, 1 ≤ γ l) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (L : Fin s → Finset (Fin n)) (hL : ∀ m, L m ⊆ C.xs)
    (Jb : tb.Vb.X.IdealSheafData) (hJin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (tb.colour C L) Jb) (hJicl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf Jb)
    (hball : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ τb τb' : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') : ℝ) < Vp.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (C.coord l) ^ γ l) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb) Jb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb') Jb)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hsf : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (τb τb' : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O)
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'))
    (h4 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') : ℝ) < Vp.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (C.coord l) ^ γ l)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink (tb.colour C L) Jb (tb.colour C L) Jb (tb.point τb) (tb.point τb') := by
  obtain ⟨R, a, b, ρ, ζ, Z, ha, hb, -, -, hcol, hρa, hρb, hζ, hZc, hZn, hbp⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tilt_pair s n S C hdom γ hγ tb L hL O Vp hac hsf τb τb' h1 h2 h3 h4
  obtain ⟨U, hζU, hU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.tilt_valuation_criterion p R (Jb.comap a) (Jb.comap b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.integrally_closed_ideal_sheaf_smooth_pullback p tb.Vb R a ha Jb hJicl)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.integrally_closed_ideal_sheaf_smooth_pullback p tb.Vb R b hb Jb hJicl) ζ Z hZc hZn (by
      intro O₁ _ _ _ V₁ hac₁ hsf₁ σ hσ hZ
      obtain ⟨τ₁, e₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.exists_residue_hom_of_point tb (σ ≫ a)
      obtain ⟨τ₂, e₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.exists_residue_hom_of_point tb (σ ≫ b)
      obtain ⟨t1, t2, t3, t4⟩ := hbp O₁ V₁ hac₁ hsf₁ σ hσ hZ τ₁ τ₂ e₁ e₂
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, e₁, e₂]
      exact hball O₁ V₁ hac₁ hsf₁ τ₁ τ₂ t1 t2 t3 t4)
  obtain ⟨W, hW, hζW, hWU⟩ : ∃ W : R.X.Opens, W ∈ R.X.affineOpens ∧ ζ ∈ W ∧ W ≤ U :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp R.X.isBasis_affineOpens) hζU
  let ρ'' : Spec (CommRingCat.of O) ⟶ W :=
    IsOpenImmersion.lift W.ι ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.range_subset_of_closed_points_mem ρ W (fun x hx => (hζ x hx) ▸ hζW))
  have hfac : ρ'' ≫ W.ι = ρ := IsOpenImmersion.lift_fac _ _ _
  have hcol' : ∀ m, (W.ι ≫ a) ⁻¹' tb.colour C L m = (W.ι ≫ b) ⁻¹' tb.colour C L m := by
    intro m
    ext x
    exact Set.ext_iff.mp (hcol m) (W.ι x)
  have hid' : Jb.comap (W.ι ≫ a) = Jb.comap (W.ι ≫ b) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.comap_opens_ι_eq_of_affine_eq (Jb.comap a) (Jb.comap b) U hU W hWU
  have e1 : ρ'' ≫ W.ι ≫ a = tb.point τb := (Category.assoc ρ'' W.ι a).symm.trans (by rw [hfac, hρa])
  have e2 : ρ'' ≫ W.ι ≫ b = tb.point τb' := (Category.assoc ρ'' W.ι b).symm.trans (by rw [hfac, hρb])
  have ha' : Smooth (W.ι ≫ a) := inferInstance
  have hb' : Smooth (W.ι ≫ b) := inferInstance
  exact ⟨hJin, hJin, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.varietyOfAffineOpen R ⟨W, hW⟩, W.ι ≫ a, W.ι ≫ b, ρ'', ha', hb', hcol', hid', e1, e2⟩

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isSmoothLink_of_sameDomain (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hstr : χ.IsStrictWithColours X L γ)
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (hJb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ L tb Jb)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hsf : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (j j' : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hsd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ.C j j')
    (τb τb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))
    (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink (tb.colour χ.C L) Jb (tb.colour χ.C L) Jb (tb.point τb) (tb.point τb') := by
  have hr : 2 ≤ X.r0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent s X χ L γ hstr O Vp j hj
  have hα : ∀ i, χ.C.α i = X.r0 * γ i := hstr.2.2.2.1
  have hγ : ∀ l ∈ χ.C.xs, 1 ≤ γ l := hstr.2.2.2.2.2.2.1
  have hL : ∀ m, L m ⊆ χ.C.xs := fun m => (hstr.2.2.2.2.2.2.2 m).1
  obtain ⟨hsc, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.same_center_of_same_domain Vp χ X.r0 (by omega) γ hα j j' hj _ hc hsd
  obtain ⟨hsb, hdb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_descent Vp hac χ X.r0 hr γ hα j j' hj hj' _ _ hc hc' hsc hd
  rw [map_prod (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)] at hdb
  simp only [map_pow] at hdb
  have hball : ∀ (O₁ : Type u) [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁ →
      ∀ σb σb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O₁,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') : ℝ) < V₁.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (χ.C.coord l) ^ γ l) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V₁ (tb.point σb) Jb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V₁ (tb.point σb') Jb := by
    intro O₁ _ _ _ V₁ hac₁ hsf₁ σb σb' ht ht' hsb₁ hd₁
    obtain ⟨k, hk, hkc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint V₁ χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) ht
    obtain ⟨k', hk', hkc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint V₁ χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') ht'
    have hd₂ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') : ℝ) < V₁.v ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (∏ l, χ.C.coord l ^ γ l)) := by
      simpa only [map_prod, map_pow] using hd₁
    obtain ⟨hsc₁, hdv₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_ascent V₁ hac₁ χ X.r0 hr γ hα k k' hk hk' _ _ hkc hkc' hsb₁ hd₂
    rw [hJb.2.2 O₁ V₁ hac₁ hsf₁ k σb hk hkc, hJb.2.2 O₁ V₁ hac₁ hsf₁ k' σb' hk' hkc',
      hJ.2.2 O₁ V₁ hac₁ hsf₁ χ L γ hstr k k' hk hk' hsc₁ hdv₁]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isSmoothLink_of_ball χ.C hstr.1 γ hγ tb L hL Jb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.sncInput_of_tilt_ideal hS X χ L γ hstr tb J D Jb hJb) hJb.1 hball
    O Vp hac hsf τb τb' hc.1 hc'.1 hsb hdb

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.SameDomainLinks
