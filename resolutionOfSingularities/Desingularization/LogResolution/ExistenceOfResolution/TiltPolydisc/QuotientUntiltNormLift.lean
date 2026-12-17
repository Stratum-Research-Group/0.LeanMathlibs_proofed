import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.QuotientUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNormLift
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientUntiltNormLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormBoundOnIntegralClosure V := by
  intro _ k K _ _ _ n S _ C R ιR T Ts m a as hT hTs ha has hicl j τ₀ _ hξ
  let ξ := j (C.equation p)
  let ψ0 : S ⧸ Ideal.span {C.equation p} →+* WittVector p O ⧸ Ideal.span {ξ} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) (by
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  let ψ := ψ0.comp ιR
  have hψ : ∀ s : S, ψ0 (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := fun s => rfl
  let M : ℝ := ⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (Ts f)) : ℝ)
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun f => Real.iSup_nonneg fun _ => NNReal.coe_nonneg _
  have hMT : ∀ f (hf : f ∈ T), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ ⟨f, hT f hf⟩) ≤ M := by
    intro f hf
    have e : ψ ⟨f, hT f hf⟩ = Ideal.Quotient.mk _ (j (Ts f)) := by
      show ψ0 (ιR ⟨f, hT f hf⟩) = _
      rw [← hTs f hf, hψ]
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ]
    have hb : BddAbove (Set.range fun g => ⨆ (_ : g ∈ T), (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (Ts g)) : ℝ)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨g, rfl⟩
      exact Real.iSup_le (fun _ => by exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.1 _) zero_le_one
    refine le_trans ?_ (le_ciSup hb f)
    exact (ciSup_pos (f := fun _ : f ∈ T => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (Ts f)) : ℝ)) hf).ge
  have hspanT : Submodule.span R (T : Set K) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.normBall hξ ψ M hM0 :=
    Submodule.span_le.2 fun f hf => ⟨hT f hf, hMT f hf⟩
  have hI : Submodule.span R ((Submodule.span R (T : Set K) ^ m : Submodule R K) : Set K) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.normBall hξ ψ (M ^ m) (pow_nonneg hM0 m) := by
    rw [Submodule.span_eq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.pow_le_normBall hξ ψ _ M hM0 hspanT m
  obtain ⟨N, c, hN, hc, heq⟩ := hicl
  have hcR : ∀ l, ∃ h : c l ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ ⟨c l, h⟩) ≤ (M ^ m) ^ l := fun l =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.pow_le_normBall hξ ψ _ (M ^ m) (pow_nonneg hM0 m) hI l (hc l)
  choose hcR hcB using hcR
  let x : R := ⟨a, ha⟩
  have heqR : x ^ N + ∑ i ∈ Finset.range N, (⟨c (N - i), hcR _⟩ : R) * x ^ i = 0 := by
    apply Subtype.ext
    simpa [x] using heq
  have hxa : ψ x = Ideal.Quotient.mk _ (j as) := by
    show ψ0 (ιR ⟨a, ha⟩) = _
    rw [← has, hψ]
  have hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j as) := by rw [hxa, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ]
  rw [← hX]
  by_contra hlt
  rw [not_le] at hlt
  have hXpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) := lt_of_le_of_lt (pow_nonneg hM0 m) hlt
  have h2 := congrArg ψ heqR
  rw [map_add, map_pow, map_sum, map_zero] at h2
  have h3 := eq_neg_of_add_eq_zero_left h2
  have h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (∑ i ∈ Finset.range N, ψ ((⟨c (N - i), hcR _⟩ : R) * x ^ i)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) ^ N := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_sum_lt hξ _ _ _ (pow_pos hXpos N) fun i hi => ?_
    rw [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mul hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_pow hξ]
    have hi' : i < N := Finset.mem_range.1 hi
    have hk : N - i ≠ 0 := by omega
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ ⟨c (N - i), hcR _⟩) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) ^ i ≤ (M ^ m) ^ (N - i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) ^ i :=
          mul_le_mul_of_nonneg_right (hcB _) (pow_nonneg hXpos.le _)
      _ < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) ^ (N - i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt (pow_nonneg hM0 m) hk) (pow_pos hXpos i)
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ x) ^ N := by rw [← pow_add]; congr 1; omega
  have h5 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ) h3
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_pow hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_neg hξ] at h5
  rw [← h5] at h4
  exact lt_irrefl _ h4

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNormLift
