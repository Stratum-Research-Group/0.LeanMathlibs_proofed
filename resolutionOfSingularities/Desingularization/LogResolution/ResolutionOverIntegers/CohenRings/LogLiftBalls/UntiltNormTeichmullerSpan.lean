import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.isDistinguished_apply_distinguishedPowerSeries (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by
  have e : ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
    simp only [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e]; exact isDistinguishedSubTeichmuller V π₀ (ψ h) hπ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.valuation_ne_zero (V : PerfectCompleteValuation p O) {a : O} (ha : a ≠ 0) : V.v a ≠ 0 := fun h0 => ha (V.eq_zero a h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.untiltNorm_neg (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨_, hmul, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ (isUnit_one.neg), one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.untiltNorm_zero (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltNorm V ξ 0 = 0 := by
  obtain ⟨_, -, -, -, hz, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  exact (hz 0).mpr (zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.untiltNorm_sum_lt (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*}
    (s : Finset ι) (F : ι → WittVector p O)
    (B : ℝ≥0) (hB : 0 < B) (hF : ∀ i ∈ s, untiltNorm V ξ (F i) < B) : untiltNorm V ξ (∑ i ∈ s, F i) < B := by
  classical
  obtain ⟨_, -, hadd, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, untiltNorm_zero V hξ]; exact hB
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (hadd _ _) (max_lt (hF j (Finset.mem_insert_self _ _))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.mem_span_of_teichmuller_mul_mem_span (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1)
    {a : O} (ha : a ≠ 0) (f : MvPowerSeries (Fin n) (WittVector p O))
    (hf : algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * f ∈ Ideal.span {distinguishedPowerSeries π₀ h}) :
    f ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
  apply GaussNormBallPoints.memSpanOfVanishesOnBall V n π₀ h f hπ
  intro ε ψ _
  have hd := isDistinguished_apply_distinguishedPowerSeries V π₀ h hπ ψ
  obtain ⟨hT, hmul, -, -, hz, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hd
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hf
  have h1 : WittVector.teichmuller p a * ψ f ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨ψ c, ?_⟩
    rw [← map_mul, hc, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := (hz _).mpr h1
  rw [hmul, hT] at h2
  exact (hz _).mp ((mul_eq_zero.mp h2).resolve_left (valuation_ne_zero V ha))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.mem_span_teichmuller_pow_of_integral_relation (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1)
    {a : O} (ha : a ≠ 0) (k d : ℕ) (c : ℕ → MvPowerSeries (Fin n) (WittVector p O))
    (g : MvPowerSeries (Fin n) (WittVector p O))
    (hd : c d - 1 ∈ Ideal.span {distinguishedPowerSeries π₀ h})
    (hrel : ∑ j ∈ Finset.range (d + 1),
      c j * (algebraMap (WittVector p O) _ (WittVector.teichmuller p a) ^ k) ^ (d - j) * g ^ j ∈
      Ideal.span {distinguishedPowerSeries π₀ h}) :
    g ∈ Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p (a ^ k)), distinguishedPowerSeries π₀ h} :
      Set (MvPowerSeries (Fin n) (WittVector p O))) := by
  have hak : a ^ k ≠ 0 := by
    intro e
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact ha (by rw [← mul_one a, ← pow_zero a, e, mul_zero])
    · have e2 : V.v a ^ k = 0 := by rw [← map_pow, e, map_zero]
      exact valuation_ne_zero V ha ((pow_eq_zero_iff hk.ne').mp e2)
  apply ChartDistanceProperties.windowLemmaUnitBall V n π₀ h g (a ^ k) hπ hak
  intro ε ψ _
  have hξ := isDistinguished_apply_distinguishedPowerSeries V π₀ h hπ ψ
  obtain ⟨hT, hmul, hadd, -, hz, hle1, hcong, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hone : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) 1 = 1 := hunit 1 isUnit_one
  have hpow : ∀ (x : WittVector p O) (m : ℕ),
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (x ^ m) = untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) x ^ m := by
    intro x m
    induction m with
    | zero => rw [pow_zero, pow_zero, hone]
    | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
  by_contra hlt
  push Not at hlt
  set G := untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) with hG
  have hGpos : 0 < G := lt_of_le_of_lt zero_le hlt
  have h0 : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (∑ j ∈ Finset.range (d + 1),
      c j * (algebraMap (WittVector p O) _ (WittVector.teichmuller p a) ^ k) ^ (d - j) * g ^ j))
      = 0 := by
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hrel
    rw [← hm, map_mul]
    exact (hz _).mpr (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  rw [map_sum, Finset.sum_range_succ] at h0
  have htop : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (c d *
      (algebraMap (WittVector p O) _ (WittVector.teichmuller p a) ^ k) ^ (d - d) * g ^ d))
      = G ^ d := by
    have hc1 : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (c d)) = 1 := by
      obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hd
      have := hcong (ψ (c d)) 1 (by
        rw [← map_one ψ, ← map_sub, ← hm, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      rw [this, hone]
    rw [Nat.sub_self, pow_zero, mul_one, map_mul, hmul, hc1, one_mul, map_pow, hpow]
  have hlow : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (∑ j ∈ Finset.range d,
      ψ (c j * (algebraMap (WittVector p O) _ (WittVector.teichmuller p a) ^ k) ^ (d - j) * g ^ j))
      < G ^ d := by
    apply untiltNorm_sum_lt V hξ _ _ _ (pow_pos hGpos d)
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, hmul, hmul, hpow, hpow, hpow, hT, ← map_pow]
    calc untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (c j)) * V.v (a ^ k) ^ (d - j) * G ^ j
        ≤ 1 * V.v (a ^ k) ^ (d - j) * G ^ j := by gcongr; exact hle1 _
      _ < 1 * G ^ (d - j) * G ^ j := by
          gcongr
          exact Nat.sub_ne_zero_of_lt hjd
      _ = G ^ d := by rw [one_mul, ← pow_add, Nat.sub_add_cancel hjd.le]
  set S := ∑ j ∈ Finset.range d,
    ψ (c j * (algebraMap (WittVector p O) _ (WittVector.teichmuller p a) ^ k) ^ (d - j) * g ^ j)
  set T := ψ (c d * (algebraMap (WittVector p O) _ (WittVector.teichmuller p a) ^ k) ^ (d - d) *
    g ^ d)
  have : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) T ≤ max (untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (S + T))
      (untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (-S)) := by
    have := hadd (S + T) (-S); rwa [add_neg_cancel_comm] at this
  rw [h0, untiltNorm_neg V hξ, htop] at this
  exact absurd (lt_of_le_of_lt this (max_lt (pow_pos hGpos d) hlow)) (lt_irrefl _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.constantCoeffAlgHom (n : ℕ) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun r => by
      show MvPowerSeries.constantCoeff _ = _
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self,
        RingHom.id_apply] }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.constantCoeffAlgHom_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) (n : ℕ) : IsOpenUnitBallPoint V (fun _ : Fin n => (0 : O)) (constantCoeffAlgHom n) :=
  ⟨fun _ => by rw [Valuation.map_zero]; exact zero_lt_one,
   fun i => by
    show MvPowerSeries.constantCoeff (MvPowerSeries.X i) = _
    rw [MvPowerSeries.constantCoeff_X, WittVector.teichmuller_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.exists_sub_teichmuller_mul_mem_span_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1)
    {a : O} (ha : a ≠ 0) (g : MvPowerSeries (Fin n) (WittVector p O))
    (hg : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) ≤ V.v a) :
    ∃ hi, g - algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * hi ∈
      Ideal.span {distinguishedPowerSeries π₀ h} := by
  obtain ⟨hi, ki, e⟩ := Ideal.mem_span_pair.mp (ChartDistanceProperties.windowLemmaUnitBall V n π₀ h g a hπ ha hg)
  exact ⟨hi, Ideal.mem_span_singleton'.mpr ⟨ki, by rw [← e]; ring⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.exists_isUnit_sub_teichmuller_mul_mem_span_of_untiltNorm_eq (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1)
    {a : O} (ha : a ≠ 0) (g : MvPowerSeries (Fin n) (WittVector p O))
    (hg : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) = V.v a) :
    ∃ w, IsUnit w ∧ g - algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * w ∈
      Ideal.span {distinguishedPowerSeries π₀ h} := by
  obtain ⟨h0, k0, e⟩ := Ideal.mem_span_pair.mp
    (ChartDistanceProperties.windowLemmaUnitBall V n π₀ h g a hπ ha (fun ε ψ hψ => (hg ε ψ hψ).le))
  have hξ := isDistinguished_apply_distinguishedPowerSeries V π₀ h hπ (constantCoeffAlgHom n)
  obtain ⟨hT, hmul, -, -, -, -, hcong, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have h1 := hg _ (constantCoeffAlgHom n) (constantCoeffAlgHom_isOpenUnitBallPoint V n)
  have h2 : untiltNorm V (constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (constantCoeffAlgHom n g) =
      untiltNorm V (constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (constantCoeffAlgHom n h0 * WittVector.teichmuller p a) := by
    apply hcong
    rw [← e, map_add, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rw [h2, hmul, hT] at h1
  have h3 : untiltNorm V (constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (constantCoeffAlgHom n h0) = 1 :=
    mul_right_cancel₀ (valuation_ne_zero V ha) (by rw [h1, one_mul])
  obtain ⟨w, k1, hw, e1⟩ := GaussNormBallPoints.powerSeriesQuotientDistinguishedIsLocal V n π₀ h h0 hπ h3
  refine ⟨w, hw, Ideal.mem_span_singleton'.mpr
    ⟨algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * k1 + k0, ?_⟩⟩
  rw [← e, e1]; ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans
