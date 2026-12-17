import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.BoundaryLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.StrictMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.ValuationCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TiltMovesFromGeometry
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.moveTilt_of_moveGeometry (p : ℕ) [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MovesRealizedBySmoothCorrespondences.{u} p) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqNearOfIdealNormEq.{u} p) (hTI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealOnEveryStrictChart.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MovesRealizedByTilts.{u} p := by
  intro s T Θ sB Bs X ρ hOver hMC hEq J hTS hAdm O _ _ _ Vp hAC hSF χP LP γP hP χQ LQ γQ hQ jP jQ hjP hjQ hmove
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χP X.π X.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isStrict_of_isStrictWithColors hP) jP hjP
  obtain ⟨χ, L, γ, hχ, hOI, hz, hrest⟩ := hG sB Bs s X ρ hOver hMC hEq _ hx
  haveI := hOI
  obtain ⟨j, hj, hsame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hSF X.π X.B χP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isStrict_of_isStrictWithColors hP) jP hjP x hsp χ hz
    hχ.2.2.2.2.1
  have hsame' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ χP j jP hsame
  have hOM := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.move_of_isSamePoint_left Vp Bs X ρ χP χ jP j χQ jQ hmove hsame' hjP hj
  obtain ⟨tb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilts_exist_on_strict_charts p s X χ L γ hχ
  obtain ⟨Jb, hJt, hJs⟩ := hTI s X J Θ.D hTS.1 (fun z hz => by
      obtain ⟨χ', L', γ', h1, h2, h3, tb', Jb', h4, -⟩ := hAdm.2.2 z hz
      exact ⟨χ', L', γ', h1, h2, h3, tb', Jb', h4⟩) χ L γ hχ tb
  obtain ⟨τb, hC⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_corresponding_tilt_point Vp hAC χ j hj
  obtain ⟨R, a, b, Sg, ha, hb, hsa, hsb, hcol, hPTS, hEV⟩ := hrest tb
  obtain ⟨ρ', hρ'Sg, hρa, j', τb', hj', hsQ, hC', hρb⟩ :=
    hEV O Vp hAC hSF j τb hj hC χQ LQ γQ hQ jQ hjQ hOM
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackIntegralClosure.isLocallyNoetherian_variety p tb.Vb
  haveI := ha
  haveI := hb
  have hZc : IsClosed (a ⁻¹' (tb.e.hom ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus p χ.C)) :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isClosed_boundaryLocus χ.C).preimage tb.e.hom.continuous).preimage a.continuous
  have hZn : IsNowhereDense (a ⁻¹' (tb.e.hom ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus p χ.C)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap a.continuous a.isOpenMap
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isClosed_boundaryLocus χ.C).preimage tb.e.hom.continuous)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap tb.e.hom.continuous tb.e.hom.isOpenMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isClosed_boundaryLocus χ.C)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isNowhereDense_boundaryLocus χ.C hχ.1))
  obtain ⟨U, hSgU, hU⟩ := hV R (Jb.comap a) (Jb.comap b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth a Jb hJt.1)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth b Jb hJt.1) Sg _ hZc hZn
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.moveTilt_valuation_condition Bs X ρ J hTS Θ.D χ L γ hχ tb Jb hJt R a b Sg hcol hPTS)
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocalRing_of_perfectValuation Vp
  have hcl : ∀ y : Spec (CommRingCat.of O), IsClosed ({y} : Set (Spec (CommRingCat.of O))) →
      y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O := fun y hy => PrimeSpectrum.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.asIdeal_eq_maximalIdeal_of_isClosed y hy)
  obtain ⟨W, hW, hcW, hWU⟩ : ∃ W : R.X.Opens, W ∈ R.X.affineOpens ∧ ρ'.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O) ∈ W ∧ W ≤ U :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp R.X.isBasis_affineOpens) (hSgU (hρ'Sg _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isClosed_closedPoint O)))
  let R'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.varietyOfAffineOpen R ⟨W, hW⟩
  let ρ'' : Spec (CommRingCat.of O) ⟶ W :=
    IsOpenImmersion.lift W.ι ρ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.range_subset_of_closed_points_mem ρ' W (fun y hy => (hcl y hy) ▸ hcW))
  have hfac : ρ'' ≫ W.ι = ρ' := IsOpenImmersion.lift_fac _ _ _
  have ha' : Smooth (W.ι ≫ a) := inferInstance
  have hb' : Smooth (W.ι ≫ b) := inferInstance
  have hsa' : (W.ι ≫ a) ≫ tb.Vb.s = R''.s := by rw [Category.assoc, hsa]; rfl
  have hsb' : (W.ι ≫ b) ≫ tb.Vb.s = R''.s := by rw [Category.assoc, hsb]; rfl
  have hcol' : ∀ m, (W.ι ≫ a) ⁻¹' tb.colour χ.C L m = (W.ι ≫ b) ⁻¹' tb.colour χ.C L m := by
    intro m
    ext y
    exact Set.ext_iff.mp (hcol m) (W.ι y)
  have hid' : Jb.comap (W.ι ≫ a) = Jb.comap (W.ι ≫ b) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.comap_opens_ι_eq_of_affine_eq (Jb.comap a) (Jb.comap b) U hU W hWU
  have e1 : ρ'' ≫ W.ι ≫ a = tb.point τb := (Category.assoc ρ'' W.ι a).symm.trans (by rw [hfac, hρa])
  have e2 : ρ'' ≫ W.ι ≫ b = tb.point τb' := (Category.assoc ρ'' W.ι b).symm.trans (by rw [hfac, hρb])
  exact ⟨χ, L, γ, tb, Jb, hχ, hJt, hJs, j, j', τb, τb', hj, hsame', hC, hj', hsQ, hC', R'', W.ι ≫ a, W.ι ≫ b,
    ha', hb', hsa', hsb', hcol', hid', ρ'', e1, e2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TiltMovesFromGeometry
