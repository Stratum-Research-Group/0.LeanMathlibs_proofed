import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.OmegaThetaSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.RowRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.SortedMinors
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.JetGenerationBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.jet_generation_bound {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsLeGeneratorNorms.{u} p := by
  intro V I T N h m hN hh O _ _ _ Vp _hA _hS χ j M Jg Tl g rr ss hc _hUU hGG hTl had _hg hdec hgen
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hc.2
  have hT1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_le_one Vp χ j hξ T
  have hc0 : ∀ Tl' : χ.S, χ.IsLiftOfSection T Tl' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl' ^ (N - 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ (N - 1) := by
    intro Tl' hTl'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_pow Vp hξ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_lift Vp χ j hξ T hTl']
  have hle1 : ∀ x : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x ≤ 1 :=
    fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).2.2.2.2.2.1 x
  refine ⟨?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm
    apply csSup_le'
    rintro r ⟨Jg', Tl', g', rr', ss', f, hdec', hf, rfl⟩
    choose bb ww ee hww hgg using fun a => hgen (g' a) (hdec'.2.2.2.1 a)
    have hrows := fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.exists_row_relation Vp χ j hc hGG hdec'.1 hTl hdec'.2.1 had hdec'.2.2.1 g rr ss hdec (g' a) (rr' a) (ss' a)
      (hdec'.2.2.2.2 a) (bb a) (ww a) (ee a) (hww a) (hgg a)
    choose B hrow _hval using hrows
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.omega_step Vp hξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg' g' ss') (fun _ => M) B
      (fun _ k l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) l - ss k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) l) 1 (j Tl' ^ (N - 1))
      (fun a i => by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix] using hrow a i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm Vp χ j Jg g ss m) ?_ f
    · refine hb.trans (max_le_max le_rfl ?_)
      rw [hc0 Tl' hdec'.2.1]
      exact pow_le_pow_of_le_one zero_le hT1 (by omega)
    · intro r g'' hg''
      have e : (Matrix.of fun a l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g (r a)) l - ss (r a) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) l).submatrix id g'' =
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id g'').submatrix r id := rfl
      rw [e]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.norm_det_submatrix_le_of_strictMono Vp hξ _ _ (fun f0 hf0 => ?_) r
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm
      refine le_csSup ⟨1, ?_⟩ ⟨f0, g'', hf0, hg'', rfl⟩
      rintro _ ⟨-, -, -, -, rfl⟩
      exact hle1 _
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm
    apply csSup_le'
    rintro r ⟨Jg', Tl', g', rr', ss', f, hdec', hf, rfl⟩
    choose bb ww ee hww hgg using fun a => hgen (g' a) (hdec'.2.2.2.1 a)
    have hrows := fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.exists_row_relation Vp χ j hc hGG hdec'.1 hTl hdec'.2.1 had hdec'.2.2.1 g rr ss hdec (g' a) (rr' a) (ss' a)
      (hdec'.2.2.2.2 a) (bb a) (ww a) (ee a) (hww a) (hgg a)
    choose B hrow hval using hrows
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.theta_step Vp hξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg' g' ss') (fun _ => M) B
      (fun _ k l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) l - ss k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) l) (fun _ k => j Tl ^ (N - 1) * rr k) 1
      (j Tl' ^ (N - 1)) rr' (fun a i => by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix] using hrow a i) hval (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm Vp χ j Jg Tl g rr ss N m) ?_ f
    · change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j Tl' ^ (N - 1) * rr' a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg' g' ss') f).det ≤ _
      refine hb.trans (max_le_max le_rfl ?_)
      rw [hc0 Tl' hdec'.2.1, ← pow_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m) _) zero_le)
      rw [← pow_add]
      exact pow_le_pow_of_le_one zero_le hT1 (by omega)
    · intro r g'' hg''
      set X : Matrix (Fin M) (Fin (m + 1)) (WittVector p O) := Matrix.of fun b (k : Fin (m + 1)) =>
        Fin.cases (motive := fun _ => WittVector p O) (j Tl ^ (N - 1) * rr b)
          (fun k' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss b (g'' k')) k with hX
      have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j Tl ^ (N - 1) * rr (r a))
          (Matrix.of fun a l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g (r a)) l - ss (r a) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) l) g'' = X.submatrix r id := by
        ext a k
        refine Fin.cases ?_ (fun k' => ?_) k <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix]
      rw [e]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.norm_det_submatrix_le_of_strictMono Vp hξ _ _ (fun f0 hf0 => ?_) r
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm
      refine le_csSup ⟨1, ?_⟩ ⟨f0, g'', hf0, hg'', ?_⟩
      · rintro _ ⟨-, -, -, -, rfl⟩
        exact hle1 _
      · congr 1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.JetGenerationBound
