import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TeichmullerTwistNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.valuation_constantCoeff_lt_one_of_untiltNorm {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x : WittVector p O) (h : untiltNorm Vp ξ x < 1) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  obtain ⟨c, hc⟩ := hN.2.2.2.2.2.2.2.2.1 x
  have hmem := (hN.2.2.2.1 x c).1 (le_of_eq hc)
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have h2 := Ideal.mem_map_of_mem (WittVector.constantCoeff (p := p) (R := O)) hmem
  rw [Ideal.map_span, Set.image_pair] at h2
  have e1 : WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
    WittVector.teichmuller_coeff_zero p c
  have e2 : WittVector.constantCoeff (WittVector.teichmuller p a + (p : WittVector p O) * w) = a := by
    rw [map_add, map_mul, map_natCast]
    simp only [CharP.cast_eq_zero, zero_mul, add_zero]
    exact WittVector.teichmuller_coeff_zero p a
  rw [e1, e2] at h2
  obtain ⟨y, z, e⟩ := Ideal.mem_span_pair.1 h2
  rw [← e]
  have hcv : Vp.v c < 1 := by rw [← hc]; exact h
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one y)) hcv
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one z)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.exists_teichmuller_eq_of_norm_sub_one_lt_one (hAC : MonicPolynomialsHaveRoots Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (g : (UntiltField Vp ξ)ˣ)
    (hg : untiltFieldNorm Vp ξ ((g : UntiltField Vp ξ) - 1) < 1) :
    ∃ c : Oˣ, toUntiltField Vp ξ (WittVector.teichmuller p (c : O)) = g ∧ Vp.v ((c : O) - 1) < 1 := by
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  have hg1 := norm_eq_one_of_norm_sub_one_lt_one hC hξ hg
  obtain ⟨x, hx⟩ := ((hC ξ hξ).2.2.2.2.2.2 g).1 hg1.le
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.sharpSurjectiveOfAlgClosed Vp hAC ξ hξ a
  have e : (Ideal.Quotient.mk (Ideal.span {ξ}) a) = Ideal.Quotient.mk _ (WittVector.teichmuller p c) :=
    Ideal.Quotient.eq.2 hc
  have hgc : toUntiltField Vp ξ (WittVector.teichmuller p c) = g := by rw [toUntiltField, RingHom.comp_apply, ← e, hx]
  have hvc : Vp.v c = 1 := by
    rw [← hN.1 c, ← (hC ξ hξ).1, ← (hC ξ hξ).2.2.2.2.2.1, ← hg1, ← hgc]; rfl
  have hu : IsUnit c := isUnit_of_dvd_one (Vp.dvd_of_le 1 c (by rw [map_one, hvc]))
  refine ⟨hu.unit, hgc, ?_⟩
  have e3 : untiltFieldNorm Vp ξ ((g : UntiltField Vp ξ) - 1) = untiltNorm Vp ξ (WittVector.teichmuller p c - 1) := by
    rw [← hgc, ← map_one (toUntiltField Vp ξ), ← map_sub, toUntiltField, RingHom.comp_apply, (hC ξ hξ).2.2.2.2.2.1,
      (hC ξ hξ).1]
  have h4 := valuation_constantCoeff_lt_one_of_untiltNorm hξ _ (e3 ▸ hg)
  rw [map_sub, map_one] at h4
  rw [IsUnit.unit_spec]
  exact (congrArg (fun y => Vp.v (y - 1)) (WittVector.teichmuller_coeff_zero p c)).symm.trans_lt h4
    |>.trans_le le_rfl
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.seminorm_pow (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) (n : ℕ) :
    P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, seminorm_eq_norm_eval P P.R.one_mem]
    have e : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
    rw [e, map_one, untiltFieldNorm_one hC P.dist, NNReal.coe_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih, seminorm_eq_norm_eval P (P.R.mul_mem (P.R.pow_mem hx n) hx), seminorm_eq_norm_eval P (P.R.pow_mem hx n),
      seminorm_eq_norm_eval P hx]
    have e : (⟨x ^ n * x, P.R.mul_mem (P.R.pow_mem hx n) hx⟩ : P.R) =
        ⟨x ^ n, P.R.pow_mem hx n⟩ * ⟨x, hx⟩ := rfl
    rw [e, map_mul, untiltFieldNorm_mul hC P.dist, NNReal.coe_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.untiltIdealNorm_eq_seminorm_of_span_singleton (hC : UntiltFieldIsValued Vp) {V : PointSpace k K}
    (sep : ∀ R ∈ V, ∀ R' ∈ V, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R') {J : IdealSheaf k K} {P : UntiltPoint Vp k K t} {R : Subalgebra k K} (hRV : R ∈ V)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {m : K} (hm : m ∈ R) (hJ : J R = spanIn R {m}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P = P.seminorm m := by
  have uP : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R' → R' = R :=
    fun R' hR' h => MoveInvariantSeminorm.center_unique hC sep P hR' hRV h hc
  have hSR : ({m} : Set K) ⊆ R := Set.singleton_subset_iff.2 hm
  have hmJ : m ∈ J R := by rw [hJ]; exact Submodule.subset_span rfl
  refine le_antisymm ?_ (MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC P hRV hc uP hSR hJ hmJ)
  have hz : (0 : K) ∈ J R := by rw [hJ]; exact (Submodule.span R _).zero_mem
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine csSup_le ⟨_, R, hRV, hc, 0, hz, rfl⟩ ?_
  rintro t ⟨R', hR', hcR', f, hf, rfl⟩
  obtain rfl := uP R' hR' hcR'
  rw [hJ] at hf
  have h0 : 0 ≤ P.seminorm m := by rw [seminorm_eq_norm_eval P (hc.1 hm)]; exact NNReal.coe_nonneg _
  exact (MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC P hc hSR _ h0 (fun s hs => by rw [Set.mem_singleton_iff.1 hs]) f hf).2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
