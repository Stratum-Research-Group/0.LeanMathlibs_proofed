import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ThetaBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantBoundOfInterior
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.JetPullbackOver
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.PositivityOfFunctionNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PsiTransferCondition
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct.OneAddXPowProduct
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferOfRowReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.row_sub_decompose {K n₂ : ℕ} (gi σ dE1 w δ : WittVector p O) (b τ jh β : Fin K → WittVector p O)
    (x : Fin K → Fin n₂ → WittVector p O) (y P : Fin n₂ → WittVector p O) :
    (gi - σ * dE1) - ∑ k, b k * ∑ l, (x k l - τ k * y l) * P l =
      (gi - ∑ k, (b k * ∑ l, x k l * P l + jh k * β k) - δ * ∑ l, y l * P l) + ∑ k, jh k * β k
        - σ * (dE1 - w * ∑ l, y l * P l) + (δ - σ * w + ∑ k, b k * τ k) * ∑ l, y l * P l := by
  have h1 : ∑ k, b k * ∑ l, (x k l - τ k * y l) * P l =
      ∑ k, b k * ∑ l, x k l * P l - (∑ k, b k * τ k) * ∑ l, y l * P l := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    congr 1
    exact Finset.sum_comm
  have h2 : ∑ k, (b k * ∑ l, x k l * P l + jh k * β k) = ∑ k, b k * ∑ l, x k l * P l + ∑ k, jh k * β k :=
    Finset.sum_add_distrib
  rw [h1, h2]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.jetTransfer_of_rowReduction (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.RowReductionAcrossCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.JetTransferAcrossCharts.{u} p := by
  intro V s π ι B hCRS I T hπ N O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ ha₁ ha₂ hsame hU₁ hU₂ Jg₁ hJg₁
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.isDomain Vp
  have hξ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (χ₁.C.equation p)) := hc₁.2
  have hξ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (χ₂.C.equation p)) := hc₂.2
  have hspan : Ideal.span {j₁ (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)} := hsame.1
  have hξ21 : j₂ (χ₂.C.equation p) ∈ Ideal.span {j₁ (χ₁.C.equation p)} := hspan ▸ Ideal.subset_span rfl
  obtain ⟨Jg₂, hJg₂, P, w, hw, hE, hG⟩ := hC V s π B hCRS I O Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ hsame Jg₁ hJg₁
  refine ⟨Jg₂, hJg₂, P, ?_⟩
  intro Tl₁ Tl₂ hTl₁ hTl₂ hF₁ hF₂ g rr σ hg hdec
  obtain ⟨K, h, b, β, δ, hmem, hval, hrow⟩ := hG g hg
  obtain ⟨k₁, hk₁, r₁, v₁, hv₁, hTe₁⟩ := hF₁
  obtain ⟨k₂, hk₂, r₂, v₂, hv₂, hTe₂⟩ := hF₂
  obtain ⟨c₁, w₁, hw₁, hcw₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_teichmuller_form_of_adapted Vp hc₁ hk₁ hv₁ hTe₁
  obtain ⟨c₂, w₂, hw₂, hcw₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_teichmuller_form_of_adapted Vp hc₂ hk₂ hv₂ hTe₂
  have hf₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₁ j₁ T = Vp.v c₁ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_lift Vp χ₁ j₁ hξ₁ T hTl₁, hcw₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ₁ c₁ hw₁]
  have hf₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₂ j₂ T = Vp.v c₂ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_lift Vp χ₂ j₂ hξ₂ T hTl₂, hcw₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ₂ c₂ hw₂]
  have hTT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.functionNorm_eq_of_sameUntiltPoint Vp χ₁ χ₂ j₁ j₂ hsame T
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.functionNorm_pos_of_adapted Vp χ₁ j₁ T hc₁ ⟨Tl₁, hTl₁, k₁, hk₁, r₁, v₁, hv₁, hTe₁⟩
    rw [hf₁, h0, map_zero] at this; exact lt_irrefl _ this
  obtain ⟨U, -, hUe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_unit_teichmuller_of_untiltNorm_eq Vp hξ₁ hw₁ hw₂ (by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ₁ c₁ hw₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ₁ c₂ hw₂, ← hf₁, hTT, hf₂])
  set c₀ := j₁ Tl₁ ^ (N - 1) with hc₀
  have hT2 : j₂ Tl₂ ^ (N - 1) = c₀ * U ^ (N - 1) := by rw [hcw₂, hUe, hc₀, hcw₁, mul_pow]
  have hdecomp : ∀ k, ∃ ρ τ : WittVector p O, j₂ (h k) = j₂ Tl₂ ^ (N - 1) * ρ + τ * j₂ (χ₂.C.equation p) := by
    intro k
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) (j₂ (h k)) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₂ j₂ I := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
      refine le_csSup ⟨1, ?_⟩ ⟨h k, hmem k, rfl⟩
      rintro _ ⟨s', -, rfl⟩
      exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ₂).2.2.2.2.2.1 _
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) (j₂ (h k)) ≤ Vp.v (c₂ ^ (N - 1)) := by
      have := h1.trans hU₂
      rw [map_pow, ← hf₂]; exact_mod_cast this
    obtain ⟨a, a', ha⟩ := Ideal.mem_span_pair.mp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_le_iff Vp hξ₂ _ _).mp h2)
    refine ⟨a * (↑(hw₂.unit⁻¹) ^ (N - 1)), a', ?_⟩
    rw [← ha, hcw₂, mul_pow, map_pow]
    have h' : w₂ ^ (N - 1) * (↑(hw₂.unit⁻¹) : WittVector p O) ^ (N - 1) = 1 := by
      rw [← mul_pow, hw₂.mul_val_inv, one_pow]
    linear_combination (-(a * WittVector.teichmuller p c₂ ^ (N - 1))) * h'
  choose ρ τ hρτ using hdecomp
  set 𝔞 : Ideal (WittVector p O) := Ideal.span {c₀, j₁ (χ₁.C.equation p)} with h𝔞
  have hsubξ : Ideal.span {j₁ (χ₁.C.equation p)} ≤ 𝔞 := Ideal.span_mono (by simp)
  have hsubc : Ideal.span {c₀} ≤ 𝔞 := Ideal.span_mono (by simp)
  have hκ : δ - σ * w + ∑ k, b k * τ k ∈ Ideal.span {c₀} := by
    have hid : j₂ (χ₂.C.equation p) * (δ - σ * w + ∑ k, b k * τ k) = c₀ * (rr - U ^ (N - 1) * ∑ k, b k * ρ k) := by
      have e1 : j₁ g = c₀ * rr + σ * (w * j₂ (χ₂.C.equation p)) := by rw [hdec, hw]
      have e2 : j₁ g = ∑ k, b k * j₂ (h k) + δ * j₂ (χ₂.C.equation p) := by rw [← hval]; ring
      have e3 : ∑ k, b k * j₂ (h k) = c₀ * U ^ (N - 1) * ∑ k, b k * ρ k + (∑ k, b k * τ k) * j₂ (χ₂.C.equation p) := by
        simp only [hρτ, hT2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      rw [e3] at e2
      linear_combination e1 - e2
    have hc1 : c₀ = WittVector.teichmuller p (c₁ ^ (N - 1)) * w₁ ^ (N - 1) := by rw [hc₀, hcw₁, mul_pow, map_pow]
    have hm : j₂ (χ₂.C.equation p) * (δ - σ * w + ∑ k, b k * τ k) ∈
        Ideal.span {WittVector.teichmuller p (c₁ ^ (N - 1))} := by
      rw [hid, hc1, mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct.mem_span_teichmuller_of_distinguished_mul_mem Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ₂ (pow_ne_zero _ hc₁0) hm)
    rw [← hy]
    refine Ideal.mem_span_singleton'.mpr ⟨y * (↑(hw₁.unit⁻¹) ^ (N - 1)), ?_⟩
    rw [hc1]
    have h' : w₁ ^ (N - 1) * (↑(hw₁.unit⁻¹) : WittVector p O) ^ (N - 1) = 1 := by
      rw [← mul_pow, hw₁.mul_val_inv, one_pow]
    linear_combination (y * WittVector.teichmuller p (c₁ ^ (N - 1))) * h'
  refine ⟨K, h, ρ, τ, b, fun k => ⟨hmem k, hρτ k⟩, ?_, fun i => ?_⟩
  · rw [hval]; exact Ideal.mul_mem_left _ _ hξ21
  · have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.row_sub_decompose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ g i) σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (χ₁.C.equation p) i) w δ b τ (fun k => j₂ (h k)) (fun k => β k i)
      (fun k l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (h k) l) (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) (fun l => P l i)
    beta_reduce at e
    rw [e]
    refine add_mem (sub_mem (add_mem (hsubξ (hrow i)) ?_) ?_) ?_
    · refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ ?_
      rw [hρτ k, hT2]
      exact add_mem (hsubc (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))))
        (hsubξ (Ideal.mul_mem_left _ _ hξ21))
    · exact Ideal.mul_mem_left _ _ (hsubξ (hE i))
    · exact Ideal.mul_mem_right _ _ (hsubc hκ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.psiTransfer_of_rowReduction (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.RowReductionAcrossCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PsiTransferAcrossCharts.{u} p := by
  intro V s π ι B hCRS I T hπ O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ ha₁ ha₂ hsame hF₁ hF₂ Jg₁ hJg₁
  have hξ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₂ (χ₂.C.equation p)) := hc₂.2
  have hspan : Ideal.span {j₁ (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)} := hsame.1
  have hξ21 : j₂ (χ₂.C.equation p) ∈ Ideal.span {j₁ (χ₁.C.equation p)} := hspan ▸ Ideal.subset_span rfl
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.isDomain Vp
  obtain ⟨Jg₂, hJg₂, P, w, hw, hE, hG⟩ := hC V s π B hCRS I O Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ hsame Jg₁ hJg₁
  refine ⟨Jg₂, hJg₂, P, ?_⟩
  intro g σ hg hgv
  obtain ⟨K, h, b, β, δ, hmem, hval, hrow⟩ := hG g hg
  have hvan : ∀ k, ∃ τ : WittVector p O, τ * j₂ (χ₂.C.equation p) = j₂ (h k) := by
    intro k
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) (j₂ (h k)) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₂ j₂ I := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
      refine le_csSup ⟨1, ?_⟩ ⟨h k, hmem k, rfl⟩
      rintro _ ⟨s', -, rfl⟩
      exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ₂).2.2.2.2.2.1 _
    rw [hF₂] at h1
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) (j₂ (h k)) = 0 := le_antisymm (by exact_mod_cast h1) zero_le
    exact Ideal.mem_span_singleton'.mp (((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ₂).2.2.2.2.1 _).mp h0)
  choose τ hτ using hvan
  have hκ : δ - σ * w + ∑ k, b k * τ k = 0 := by
    have hid : j₂ (χ₂.C.equation p) * (δ - σ * w + ∑ k, b k * τ k) = 0 := by
      have e1 : j₁ g = σ * (w * j₂ (χ₂.C.equation p)) := by rw [hgv, hw]
      have e2 : j₁ g = ∑ k, b k * j₂ (h k) + δ * j₂ (χ₂.C.equation p) := by rw [← hval]; ring
      have e3 : ∑ k, b k * j₂ (h k) = (∑ k, b k * τ k) * j₂ (χ₂.C.equation p) := by
        simp only [← hτ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e3] at e2
      linear_combination e1 - e2
    exact (mul_eq_zero.mp hid).resolve_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.ne_zero_of_isDistinguished Vp hξ₂)
  refine ⟨K, h, τ, b, fun k => ⟨hmem k, (hτ k).symm⟩, fun i => ?_⟩
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.row_sub_decompose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ g i) σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (χ₁.C.equation p) i) w δ b τ (fun k => j₂ (h k)) (fun k => β k i)
    (fun k l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (h k) l) (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) (fun l => P l i)
  beta_reduce at e
  rw [e, hκ, zero_mul, add_zero]
  refine sub_mem (add_mem (hrow i) ?_) (Ideal.mul_mem_left _ _ (hE i))
  refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ ?_
  rw [← hτ k]; exact Ideal.mul_mem_left _ _ hξ21

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferOfRowReduction
