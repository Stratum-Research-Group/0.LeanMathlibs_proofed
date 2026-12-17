import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.BoundaryLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.StrictMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.GenericTiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.ValuationCondition
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.moveTilt_valuation_condition {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V) (J : X.V.IdealSheafData)
    (hTS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs X ρ J) (D : ℕ) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hχ : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (hJt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ L tb Jb)
    (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (a b : R.X ⟶ tb.Vb.X) (Sg : Set R.X)
    (hcol : ∀ m, a ⁻¹' tb.colour χ.C L m = b ⁻¹' tb.colour χ.C L m)
    (hPTS : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (ρ' : Spec (CommRingCat.of O) ⟶ R.X), (∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρ'.base x ∈ Sg) →
      ∀ τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O, ρ' ≫ a = tb.point τb → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
      ∃ τb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O, ρ' ≫ b = tb.point τb' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ∧
        ∀ j : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
          ∃ j' : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ j') :
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp → ∀ σ : Spec (CommRingCat.of O) ⟶ R.X,
        (∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → σ.base x ∈ Sg) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GenericPointMapsInto σ (a ⁻¹' (tb.e.hom ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus p χ.C))ᶜ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp σ (Jb.comap a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp σ (Jb.comap b) := by
  intro O _ _ _ _ Vp hac hsf σ hσ hgen
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap]
  obtain ⟨τ₁, e₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.exists_residue_hom_of_point tb (σ ≫ a)
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocalRing_of_perfectValuation Vp
  have hcl : ∀ x : Spec (CommRingCat.of O), IsClosed ({x} : Set (Spec (CommRingCat.of O))) →
      x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O := fun x hx => PrimeSpectrum.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.asIdeal_eq_maximalIdeal_of_isClosed x hx)
  by_cases hin : (σ ≫ a).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O) ∈ ⋃ m, tb.colour χ.C L m
  · have htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) := by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hin
      rw [e₁] at hm
      change tb.e.hom.base ((tb.point τ₁).base _) ∈ ⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l at hm
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_base_apply] at hm
      obtain ⟨l, hl, hz⟩ := Set.mem_iUnion₂.1 hm
      have h0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ _).1 hz
      change τ₁ (Ideal.Quotient.mk _ (χ.C.coord l)) ∈ IsLocalRing.maximalIdeal O at h0
      have hxs : l ∈ χ.C.xs := (hχ.2.2.2.2.2.2.2 m).1 hl
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isTiltPoint_of_small_coordinate Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (fun i hi h0' => ?_) hxs
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.valuation_lt_one_of_mem_maximal Vp (IsLocalRing.maximalIdeal.isMaximal O) h0)
      apply hgen
      have hg : a.base (σ.base (genericPoint (Spec (CommRingCat.of O)))) =
          (tb.point τ₁).base (genericPoint (Spec (CommRingCat.of O))) := by
        rw [← e₁, Scheme.Hom.comp_apply]
      show tb.e.hom.base (a.base (σ.base (genericPoint (Spec (CommRingCat.of O))))) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus p χ.C
      rw [hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_base_apply, genericPoint_eq_bot_of_affine, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.mem_boundaryLocus]
      change τ₁ (Ideal.Quotient.mk _ (∏ i ∈ χ.C.xs, χ.C.coord i)) ∈ (⊥ : Ideal O)
      rw [map_prod, map_prod]
      exact Ideal.mem_bot.2 (Finset.prod_eq_zero hi h0')
    obtain ⟨τ₂, e₂, -, hall⟩ := hPTS O Vp hac hsf σ hσ τ₁ e₁ htp
    obtain ⟨k, hk, hCk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) htp
    obtain ⟨k', hk', hCk', hOMk⟩ := hall k hk hCk
    rw [e₁, e₂, hJt.2.2 O Vp hac hsf k τ₁ hk hCk, hJt.2.2 O Vp hac hsf k' τ₂ hk' hCk',
      hTS.2 O Vp hac hsf χ L γ hχ χ L γ hχ k k' hk hk' hOMk]
  · have hna : ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → (σ ≫ a).base x ∉ Jb.support := by
      intro x hx hs
      rw [hcl x hx] at hs
      exact hin (hJt.2.1 hs)
    have hnb : ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → (σ ≫ b).base x ∉ Jb.support := by
      intro x hx hs
      rw [hcl x hx] at hs
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hJt.2.1 hs)
      have h1 : σ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O) ∈ b ⁻¹' tb.colour χ.C L m := by
        rw [Scheme.Hom.comp_apply] at hm
        exact hm
      rw [← hcol m] at h1
      refine hin (Set.mem_iUnion.2 ⟨m, ?_⟩)
      rw [Scheme.Hom.comp_apply]
      exact h1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryNorm_eq_one Vp _ Jb hna, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryNorm_eq_one Vp _ Jb hnb]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.ValuationCondition
