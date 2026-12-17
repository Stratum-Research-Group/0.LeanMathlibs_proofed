import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.RescaledConstants
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerSpanMembership
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.TeichmullerBound
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.norm_constantCoeff_le_sup (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) (ξ : WittVector p O)
    (hξ : MvPowerSeries.constantCoeff Φ = ξ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (s : Finset (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}))
    (G : (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) → MvPowerSeries (Fin n) (WittVector p O))
    (hG : ∀ x, Ideal.Quotient.mk _ (G x) = x)
    (F : MvPowerSeries (Fin n) (WittVector p O)) (hF : Ideal.Quotient.mk (Ideal.span {Φ}) F ∈
      Ideal.span (↑s : Set (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff F) ≤
      s.sup (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G x))) := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) ξ hD
  obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset (R := MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})).1 hF
  have hmem : F - ∑ x ∈ s, G (f x) * G x ∈ Ideal.span {Φ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
    simp only [map_mul, hG]
    rw [← hf]; simp [smul_eq_mul]
  have hcc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.constantCoeff_mem_span hmem
  rw [hξ, map_sub, map_sum] at hcc
  rw [hN.2.2.2.2.2.2.1 _ _ hcc]
  have key : ∀ t : Finset _, t ⊆ s → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (∑ x ∈ t, MvPowerSeries.constantCoeff (G (f x) * G x)) ≤
      s.sup (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G x))) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty]
      have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ 0 = 0 := (hN.2.2.2.2.1 0).2 (Ideal.zero_mem _)
      rw [h0]; exact zero_le
    | insert a t ha ih =>
      intro hts
      rw [Finset.sum_insert ha]
      refine (hN.2.2.1 _ _).trans (max_le ?_ (ih (fun y hy => hts (Finset.mem_insert_of_mem hy))))
      rw [map_mul, hN.2.1]
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G (f a))) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G a))
          ≤ 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G a)) :=
            mul_le_mul_of_nonneg_right (hN.2.2.2.2.2.1 _) zero_le
        _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G a)) := one_mul _
        _ ≤ _ := Finset.le_sup (f := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G x)))
            (hts (Finset.mem_insert_self a t))
  exact key s le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.exists_teichmuller_bound (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (hv : Vp.v π₀ < 1)
    (Φ : MvPowerSeries (Fin n) (WittVector p O)) (hΦ : Φ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) (ξ : WittVector p O)
    (hξ : MvPowerSeries.constantCoeff Φ = ξ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (I : Ideal (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})) (hFG : I.FG)
    (hLe : ∀ F : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ F ∈ I →
      ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → ∃ F' : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ F' ∈ I ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ Φ) (ψ F) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff F'))
    (hPos : ∃ F : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ F ∈ I ∧
      MvPowerSeries.constantCoeff F ∉ Ideal.span {ξ}) :
    ∃ a : O, WittVector.teichmuller p a ∉ Ideal.span {ξ} ∧
      (∀ F : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ F ∈ I →
        ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → ∃ q : WittVector p O, ψ F - q * WittVector.teichmuller p a ∈ Ideal.span {ψ Φ}) ∧
      ∃ F : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ F ∈ I ∧
        ∃ w : WittVector p O, WittVector.teichmuller p a - w * MvPowerSeries.constantCoeff F ∈ Ideal.span {ξ} := by
  classical
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) ξ hD
  obtain ⟨s, hs⟩ := hFG
  choose G hG using fun x : MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ} => Ideal.Quotient.mk_surjective x
  set r : ℝ≥0 := s.sup (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G x))) with hr
  have hbound : ∀ F, Ideal.Quotient.mk (Ideal.span {Φ}) F ∈ I → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff F) ≤ r := by
    intro F hF
    rw [← hs] at hF
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.norm_constantCoeff_le_sup Vp Φ ξ hξ hD s G hG F hF
  obtain ⟨F0, hF0, hF0ξ⟩ := hPos
  have hpos0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff F0) := by
    rw [pos_iff_ne_zero]; intro h0; exact hF0ξ ((hN.2.2.2.2.1 _).1 h0)
  have hr0 : 0 < r := lt_of_lt_of_le hpos0 (hbound F0 hF0)
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    simp [hr] at hr0
  obtain ⟨x, hx, hxr⟩ := Finset.exists_mem_eq_sup s hsne
    (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G x)))
  have hr1 : r ≤ 1 := by rw [hr, hxr]; exact hN.2.2.2.2.2.1 _
  obtain ⟨a, ha⟩ := Vp.exists_val r hr0 hr1
  have hxI : Ideal.Quotient.mk (Ideal.span {Φ}) (G x) ∈ I := by
    rw [hG x, ← hs]; exact Ideal.subset_span hx
  refine ⟨a, ?_, ?_, G x, hxI, ?_⟩
  · intro hm
    have h0 := (hN.2.2.2.2.1 _).2 hm
    rw [hN.1, ha] at h0
    exact hr0.ne' h0
  · intro F hF ε ψ hψ
    obtain ⟨F', hF', hle⟩ := hLe F hF ε ψ hψ
    have hDψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (ψ Φ) := by rw [hΦ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.isDistinguished_apply_distinguishedPowerSeries Vp π₀ h hv ψ
    have hNψ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) (ψ Φ) hDψ
    have hmem : ψ F ∈ Ideal.span ({WittVector.teichmuller p a, ψ Φ} : Set (WittVector p O)) :=
      (hNψ.2.2.2.1 _ _).1 (hle.trans ((hbound F' hF').trans ha.ge))
    obtain ⟨q, q', hqq⟩ := Ideal.mem_span_pair.1 hmem
    refine ⟨q, ?_⟩
    rw [← hqq, add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (WittVector.teichmuller p a) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (MvPowerSeries.constantCoeff (G x)) := by
      rw [hN.1, ha, hr, hxr]
    obtain ⟨z, hz⟩ := hN.2.2.2.2.2.2.2.1 _ _ hle
    exact ⟨z, by rwa [mul_comm] at hz⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.TeichmullerBound
