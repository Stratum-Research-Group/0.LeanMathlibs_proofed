import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundedInteriorJetInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantBoundOfInterior
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.OmegaThetaSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.InteriorBoundOfTransfer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.jetInvariantsBoundedInterior_of_transfer {p : ℕ} [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.JetTransferAcrossCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantsBoundedInterior.{u} p := by
  intro V s π ι B hCRS I T hπ N h m hN O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ ha₁ ha₂ hsame hU₁ hU₂ _hlt
  have hξ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (χ₁.C.equation p)) := hc₁.2
  have hξ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (χ₂.C.equation p)) := hc₂.2
  have hspan : Ideal.span {j₁ (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)} := hsame.1
  have hξ21 : j₂ (χ₂.C.equation p) ∈ Ideal.span {j₁ (χ₁.C.equation p)} := hspan ▸ Ideal.subset_span rfl
  have hTT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₁ j₁ T = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₂ j₂ T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.functionNorm_eq_of_sameUntiltPoint Vp χ₁ χ₂ j₁ j₂ hsame T
  have hT1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₂ j₂ T ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_le_one Vp χ₂ j₂ hξ₂ T
  obtain ⟨-, -, -, -, -, hle₂, -, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ₂
  obtain ⟨Tl₂, hTl₂, hform₂⟩ := id ha₂
  have hc0 : ∀ Tl : χ₁.S, χ₁.IsLiftOfSection T Tl →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ Tl ^ (N - 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₂ j₂ T ^ (N - 1) := by
    intro Tl hTl
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_pow Vp hξ₁, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_lift Vp χ₁ j₁ hξ₁ T hTl, hTT]
  have hval' : ∀ (Jg₂ : χ₂.S →+* MvPowerSeries (Fin χ₂.n) (WittVector p O)) (Tl₁ : χ₁.S) (g : χ₁.S)
      (rr ss : WittVector p O) (K : ℕ) (hh : Fin K → χ₂.S) (ρ τ b : Fin K → WittVector p O),
      j₁ g = j₁ Tl₁ ^ (N - 1) * rr + ss * j₁ (χ₁.C.equation p) →
      (∀ k, j₂ (hh k) = j₂ Tl₂ ^ (N - 1) * ρ k + τ k * j₂ (χ₂.C.equation p)) →
      j₁ g - ∑ k, b k * j₂ (hh k) ∈ Ideal.span {j₁ (χ₁.C.equation p)} →
      j₁ Tl₁ ^ (N - 1) * rr - ∑ k, b k * (j₂ Tl₂ ^ (N - 1) * ρ k) ∈ Ideal.span {j₁ (χ₁.C.equation p)} := by
    intro _ Tl₁ g rr ss K hh ρ τ b hg hk hv
    have e : j₁ Tl₁ ^ (N - 1) * rr - ∑ k, b k * (j₂ Tl₂ ^ (N - 1) * ρ k) =
        (j₁ g - ∑ k, b k * j₂ (hh k)) - ss * j₁ (χ₁.C.equation p) + (∑ k, b k * τ k) * j₂ (χ₂.C.equation p) := by
      rw [hg]
      simp only [hk, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      ring
    rw [e]
    exact add_mem (sub_mem hv (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))) (Ideal.mul_mem_left _ _ hξ21)
  refine ⟨?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm
    apply csSup_le'
    rintro r ⟨Jg, Tl₁, g, rr, ss, f, hdec, hf, rfl⟩
    obtain ⟨Jg₂, hJg₂, P, hP⟩ :=
      hT V s π B hCRS I T hπ N O Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ ha₁ ha₂ hsame hU₁ hU₂ Jg hdec.1
    have hrows := fun a => hP Tl₁ Tl₂ hdec.2.1 hTl₂ hdec.2.2.1 hform₂ (g a) (rr a) (ss a) (hdec.2.2.2.1 a)
      (hdec.2.2.2.2 a)
    choose K hh ρ τ b hmem hval hrow using hrows
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.omega_step Vp hξ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg g ss) K b
      (fun a k l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (hh a k) l - τ a k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) P (j₁ Tl₁ ^ (N - 1))
      (fun a i => by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix] using hrow a i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ₂ j₂ I T N m) ?_ f
    · refine hb.trans ?_
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant
      refine max_le_max le_rfl ?_
      rw [hc0 Tl₁ hdec.2.1]
      exact pow_le_pow_of_le_one zero_le hT1 (by omega)
    · intro r g' hg'
      have e : (Matrix.of fun a l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (hh a (r a)) l - τ a (r a) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) =
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₂.C Jg₂ (fun a => hh a (r a)) (fun a => τ a (r a)) := rfl
      rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_congr_span Vp hspan]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm
      refine le_csSup ⟨1, ?_⟩ ⟨Jg₂, Tl₂, fun a => hh a (r a), fun a => ρ a (r a), fun a => τ a (r a), g',
        ⟨hJg₂, hTl₂, hform₂, fun a => (hmem a (r a)).1, fun a => (hmem a (r a)).2⟩, hg', rfl⟩
      rintro _ ⟨-, -, -, -, -, -, -, -, rfl⟩
      exact hle₂ _
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm
    apply csSup_le'
    rintro r ⟨Jg, Tl₁, g, rr, ss, f, hdec, hf, rfl⟩
    obtain ⟨Jg₂, hJg₂, P, hP⟩ :=
      hT V s π B hCRS I T hπ N O Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ ha₁ ha₂ hsame hU₁ hU₂ Jg hdec.1
    have hrows := fun a => hP Tl₁ Tl₂ hdec.2.1 hTl₂ hdec.2.2.1 hform₂ (g a) (rr a) (ss a) (hdec.2.2.2.1 a)
      (hdec.2.2.2.2 a)
    choose K hh ρ τ b hmem hval hrow using hrows
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.theta_step Vp hξ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg g ss) K b
      (fun a k l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (hh a k) l - τ a k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) (fun a k => j₂ Tl₂ ^ (N - 1) * ρ a k)
      P (j₁ Tl₁ ^ (N - 1)) rr (fun a i => by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix] using hrow a i)
      (fun a => hval' Jg₂ Tl₁ (g a) (rr a) (ss a) (K a) (hh a) (ρ a) (τ a) (b a) (hdec.2.2.2.2 a)
        (fun k => (hmem a k).2) (hval a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ₂ j₂ I T N m) ?_ f
    · change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j₁ Tl₁ ^ (N - 1) * rr a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg g ss) f).det ≤ _
      refine hb.trans ?_
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant
      refine max_le_max le_rfl ?_
      rw [hc0 Tl₁ hdec.2.1, ← pow_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ₂ j₂ I T N m) _) zero_le)
      rw [← pow_add]
      exact pow_le_pow_of_le_one zero_le hT1 (by omega)
    · intro r g' hg'
      have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j₂ Tl₂ ^ (N - 1) * ρ a (r a))
          (Matrix.of fun a l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (hh a (r a)) l - τ a (r a) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) g' =
          Matrix.of fun a (k : Fin (m + 1)) => Fin.cases (motive := fun _ => WittVector p O)
            (j₂ Tl₂ ^ (N - 1) * ρ a (r a))
            (fun k' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₂.C Jg₂ (fun a => hh a (r a)) (fun a => τ a (r a)) a (g' k')) k := rfl
      rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_congr_span Vp hspan]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm
      refine le_csSup ⟨1, ?_⟩ ⟨Jg₂, Tl₂, fun a => hh a (r a), fun a => ρ a (r a), fun a => τ a (r a), g',
        ⟨hJg₂, hTl₂, hform₂, fun a => (hmem a (r a)).1, fun a => (hmem a (r a)).2⟩, hg', rfl⟩
      rintro _ ⟨-, -, -, -, -, -, -, -, rfl⟩
      exact hle₂ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.InteriorBoundOfTransfer
