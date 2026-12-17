import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormMonotonicityAcrossCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.JetInvariantPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.MinorExpansions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PsiTransferCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiBoundOfTransfer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetPsiBound_of_psiTransfer {p : ℕ} [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PsiTransferAcrossCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiMonotoneAcrossCharts.{u} p := by
  intro V s π ι B hCRS I T hπ m O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ ha₁ ha₂ hsame hF₁ hF₂
  have hξ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (χ₁.C.equation p)) := hc₁.2
  have hξ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (χ₂.C.equation p)) := hc₂.2
  have hspan : Ideal.span {j₁ (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)} := hsame.1
  obtain ⟨-, -, -, -, hzero, hle1, hcong, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ₁
  obtain ⟨Tl₂, hTl₂, hform₂⟩ := id ha₂
  conv_lhs => unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm
  apply csSup_le'
  rintro r ⟨Jg₁, Tl₁, g, ss, f, hdec, hf, rfl⟩
  obtain ⟨Jg₂, hJg₂, P, hP⟩ :=
    hT V s π B hCRS I T hπ O Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ ha₁ ha₂ hsame hF₁ hF₂ Jg₁ hdec.1
  have hbd2 : ∀ (G : Fin (m + 1) → χ₂.S) (τ' : Fin (m + 1) → WittVector p O),
      (∀ a, Ideal.Quotient.mk _ (G a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ₂.c) ∧ j₂ (G a) = τ' a * j₂ (χ₂.C.equation p)) →
      ∀ s' : Fin (m + 1) → Fin χ₂.n,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₂.C Jg₂ G τ').submatrix id s').det ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ₂ j₂ I T m := by
    intro G τ' hG s'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_congr_span Vp hspan]
    obtain ⟨-, -, -, -, hzero₂, hle₂, -, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ₂
    have hmem : ∀ f' : Fin (m + 1) → Fin χ₂.n, StrictMono f' →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₂.C Jg₂ G τ').submatrix id f').det ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ₂ j₂ I T m := by
      intro f' hf'
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm
      refine le_csSup ⟨1, ?_⟩ ⟨Jg₂, Tl₂, G, τ', f', ⟨hJg₂, hTl₂, hform₂, fun a => (hG a).1, fun a => ?_⟩, hf', rfl⟩
      · rintro _ ⟨-, -, -, -, -, -, -, rfl⟩
        exact hle₂ _
      · simp [(hG a).2]
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_submatrix_eq_zero_or_sorted (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₂.C Jg₂ G τ') s' with h0 | ⟨f', hf', hd | hd⟩
    · rw [h0, (hzero₂ 0).2 (zero_mem _)]
      exact zero_le
    · rw [hd]
      exact hmem f' hf'
    · rw [hd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_neg Vp hξ₂]
      exact hmem f' hf'
  have hrows := fun a => hP (g a) (ss a) (hdec.2.2.2.1 a) (by have := hdec.2.2.2.2 a; simpa using this)
  choose K h τ b hh hrow using hrows
  let w : ∀ a, Fin (K a) → Fin (m + 1) → WittVector p O := fun a k i =>
    ∑ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (h a k) l - τ a k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) * P l (f i)
  have hcongr : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ g ss).submatrix id f).det -
      (Matrix.of fun a i => ∑ k, b a k * w a k i).det ∈ Ideal.span {j₁ (χ₁.C.equation p)} := by
    rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply, id]
    rw [Ideal.Quotient.eq]
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix, w] using hrow a (f i)
  rw [hcong _ _ hcongr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_of_sum_rows]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_sum_le Vp hξ₁ _ _ _ fun r _ => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_mul_le Vp hξ₁ _ _).trans ?_
  have hM : (Matrix.of fun a i => w a (r a) i) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₂.C Jg₂ (fun a => h a (r a)) (fun a => τ a (r a)) * P.submatrix id f := by
    ext a i
    simp [w, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix, Matrix.mul_apply]
  rw [hM]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_det_mul_le Vp hξ₁ _ _ _ (hbd2 _ _ fun a => hh a (r a))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiBoundOfTransfer
