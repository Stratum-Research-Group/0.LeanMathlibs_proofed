import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.PositivityOfFunctionNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.RowIdentity
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct.OneAddXPowProduct
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.RowRelations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.sum_mul_one_apply {n : ℕ} (x : Fin n → WittVector p O) (i : Fin n) :
    ∑ l, x l * (1 : Matrix (Fin n) (Fin n) (WittVector p O)) l i = x i := by
  simp [Matrix.one_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.exists_row_relation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) {T : Γ(V, ⊤)}
    {N M : ℕ} {Jg Jg' : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg')
    {Tl Tl' : χ.S} (hTl : χ.IsLiftOfSection T Tl) (hTl' : χ.IsLiftOfSection T Tl')
    (hF : ∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v)
    (hF' : ∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl' = χ.C.coord k ^ r * v)
    (g : Fin M → χ.S) (rr ss : Fin M → WittVector p O) (hdec : ∀ a, j (g a) = j Tl ^ (N - 1) * rr a + ss a * j (χ.C.equation p))
    (z : χ.S) (rr' ss' : WittVector p O) (hz : j z = j Tl' ^ (N - 1) * rr' + ss' * j (χ.C.equation p))
    (b : Fin M → χ.S) (w e : χ.S) (hw : IsUnit (j w)) (hgen : w * z = ∑ a, b a * g a + e * χ.C.equation p) :
    ∃ B : Fin M → WittVector p O,
      (∀ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg' z i - ss' * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg' (χ.C.equation p) i) -
        ∑ k, B k * ∑ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) l - ss k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) l) * (1 : Matrix (Fin χ.n) (Fin χ.n) (WittVector p O)) l i ∈
          Ideal.span {j Tl' ^ (N - 1), j (χ.C.equation p)}) ∧
      j Tl' ^ (N - 1) * rr' - ∑ k, B k * (j Tl ^ (N - 1) * rr k) ∈ Ideal.span {j (χ.C.equation p)} := by
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.isDomain Vp
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hc.2
  set ξ := j (χ.C.equation p) with hξdef
  obtain ⟨k₁, hk₁, r₁, v₁, hv₁, hTe₁⟩ := hF'
  obtain ⟨k₂, hk₂, r₂, v₂, hv₂, hTe₂⟩ := hF
  obtain ⟨c₁, w₁, hw₁, hcw₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_teichmuller_form_of_adapted Vp hc hk₁ hv₁ hTe₁
  obtain ⟨c₂, w₂, hw₂, hcw₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_teichmuller_form_of_adapted Vp hc hk₂ hv₂ hTe₂
  have hf₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T = Vp.v c₁ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_lift Vp χ j hξ T hTl', hcw₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ c₁ hw₁]
  have hf₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T = Vp.v c₂ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_lift Vp χ j hξ T hTl, hcw₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ c₂ hw₂]
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.functionNorm_pos_of_adapted Vp χ j T hc ⟨Tl', hTl', k₁, hk₁, r₁, v₁, hv₁, hTe₁⟩
    rw [hf₁, h0, map_zero] at this; exact lt_irrefl _ this
  obtain ⟨U, -, hUe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_unit_teichmuller_of_untiltNorm_eq Vp hξ hw₁ hw₂ (by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ c₁ hw₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ c₂ hw₂, ← hf₁, hf₂])
  set c₀ := j Tl' ^ (N - 1) with hc₀
  have hT2 : j Tl ^ (N - 1) = c₀ * U ^ (N - 1) := by rw [hcw₂, hUe, hc₀, hcw₁, mul_pow]
  set u : WittVector p O := ↑(hw.unit⁻¹) with hudef
  have hu : j w * u = 1 := hw.mul_val_inv
  set 𝔞 : Ideal (WittVector p O) := Ideal.span {c₀, ξ} with h𝔞
  have hξa : ξ ∈ 𝔞 := Ideal.subset_span (by simp)
  have hc₀a : c₀ ∈ 𝔞 := Ideal.subset_span (by simp)
  have hga : ∀ k, j (g k) ∈ 𝔞 := fun k => by
    rw [hdec k, hT2]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hc₀a)) (Ideal.mul_mem_left _ _ hξa)
  have hza : j z ∈ 𝔞 := by
    rw [hz]; exact add_mem (Ideal.mul_mem_right _ _ hc₀a) (Ideal.mul_mem_left _ _ hξa)
  have hV : j w * j z = ∑ k, j (b k) * j (g k) + j e * ξ := by
    have := congrArg j hgen
    simpa [map_sum, map_mul, map_add] using this
  have hsum : ∑ k, j (b k) * j (g k) = c₀ * U ^ (N - 1) * ∑ k, j (b k) * rr k + (∑ k, j (b k) * ss k) * ξ := by
    simp only [hdec, hT2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
  set κ := j e - j w * ss' + ∑ k, j (b k) * ss k with hκdef
  have hκid : ξ * κ = c₀ * (j w * rr' - U ^ (N - 1) * ∑ k, j (b k) * rr k) := by
    rw [hsum, hz] at hV
    linear_combination (-1 : WittVector p O) * hV
  have hκ : κ ∈ Ideal.span {c₀} := by
    have hc1 : c₀ = WittVector.teichmuller p (c₁ ^ (N - 1)) * w₁ ^ (N - 1) := by rw [hc₀, hcw₁, mul_pow, map_pow]
    have hm : ξ * κ ∈ Ideal.span {WittVector.teichmuller p (c₁ ^ (N - 1))} := by
      rw [hκid, hc1, mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct.mem_span_teichmuller_of_distinguished_mul_mem Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ (pow_ne_zero _ hc₁0) hm)
    rw [← hy]
    refine Ideal.mem_span_singleton'.mpr ⟨y * (↑(hw₁.unit⁻¹) ^ (N - 1)), ?_⟩
    rw [hc1]
    have h' : w₁ ^ (N - 1) * (↑(hw₁.unit⁻¹) : WittVector p O) ^ (N - 1) = 1 := by
      rw [← mul_pow, hw₁.mul_val_inv, one_pow]
    linear_combination (y * WittVector.teichmuller p (c₁ ^ (N - 1))) * h'
  refine ⟨fun k => u * j (b k), fun i => ?_, ?_⟩
  · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.sum_mul_one_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.linearCoefficient_eq_of_isGGMap χ.C j hJ' hJ]
    have hL : j w * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg z i + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg w i * j z =
        ∑ k, (j (b k) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) i + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (b k) i * j (g k)) + (j e * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) i + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg e i * ξ) := by
      have := congrArg (fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg s i) hgen
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_sum] at this
      exact this
    have hid := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.row_identity (j w) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg z i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg w i) (j z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg e i) ξ (j e) ss' u
      (fun k => j (b k)) (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) i) (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (b k) i) (fun k => j (g k)) ss hL hu
    have hmem : j w * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg z i - ss' * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) i) -
        ∑ k, (u * j (b k)) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) i - ss k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) i)) ∈ 𝔞 := by
      rw [hid]
      refine add_mem (add_mem (sub_mem (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hga k))
        (Ideal.mul_mem_left _ _ hza)) (Ideal.mul_mem_left _ _ hξa)) ?_
      exact Ideal.mul_mem_right _ _ ((Ideal.span_singleton_le_iff_mem _).mpr hc₀a hκ)
    have e2 := Ideal.mul_mem_left 𝔞 u hmem
    rwa [← mul_assoc, mul_comm u, hu, one_mul] at e2
  · have hsum2 : ∑ k, u * j (b k) * (j Tl ^ (N - 1) * rr k) = u * (c₀ * U ^ (N - 1) * ∑ k, j (b k) * rr k) := by
      rw [hT2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum2]
    refine Ideal.mem_span_singleton'.mpr ⟨u * κ, ?_⟩
    linear_combination u * hκid + (c₀ * rr') * hu

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.RowRelations
