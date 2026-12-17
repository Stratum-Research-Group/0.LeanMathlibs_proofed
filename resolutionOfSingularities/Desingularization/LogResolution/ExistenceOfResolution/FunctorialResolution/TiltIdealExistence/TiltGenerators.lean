import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.UniformFrobeniusPowers
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltGenerators
section

open NNReal

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_tilt_generators_bounding_untilt_norm (n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (H : Finset S) (M : ℕ) :
    ∃ (q : ℕ) (T' : Finset S), 0 < q ∧ (∏ i, C.coord i ^ C.α i) ^ (M * q) ∈ T' ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
        (τ : S →+* O) (jτ : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ →
        (max (H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p)) (jτ h)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ M)) ^ q =
          T'.sup fun t => V.v (τ t) := by
  classical
  choose sf cf hcf using fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_frobenius_power_uniform (p := p) n S C h M
  set s := H.sup sf with hs
  let c' : S → S := fun h => cf h ^ (p ^ (s - sf h))
  let xa : S := ∏ i, C.coord i ^ C.α i
  refine ⟨p ^ s, H.image c' ∪ {xa ^ (M * p ^ s)}, pow_pos hp.out.pos s,
    Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
  intro O _ _ _ V τ jτ hτ hjτ
  set w := V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) with hw
  set u := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (C.equation p)) (jτ h) with hu
  have hQ : p ^ s ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hcf' : ∀ h ∈ H, max (u h ^ p ^ s) (w ^ (M * p ^ s)) =
      max (V.v (τ (c' h))) (w ^ (M * p ^ s)) := by
    intro h hh
    have hle : sf h ≤ s := Finset.le_sup hh
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have e1 := hcf h O V τ jτ hτ hjτ
    have hc' : c' h = cf h ^ (p ^ k) := by simp only [c', hk, Nat.add_sub_cancel_left]
    have e2 : max (u h ^ p ^ sf h) (w ^ (M * p ^ sf h)) =
        max (V.v (τ (cf h))) (w ^ (M * p ^ sf h)) := by
      have := e1
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← pow_mul] at this
      exact this
    rw [hc', map_pow, map_pow, hk, pow_add, ← mul_assoc, pow_mul w, pow_mul (u h),
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, e2]
  have hxa : V.v (τ (xa ^ (M * p ^ s))) = w ^ (M * p ^ s) := by
    simp only [xa, map_pow, map_prod, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer]
  calc (max (H.sup u) (w ^ M)) ^ p ^ s
      = max (H.sup fun h => max (u h ^ p ^ s) (w ^ (M * p ^ s))) (w ^ (M * p ^ s)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_finset_sup_eq_max_sup_max, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.finset_sup_pow _ _ hQ, ← pow_mul]
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← pow_mul]
    _ = max (H.sup fun h => max (V.v (τ (c' h))) (w ^ (M * p ^ s))) (w ^ (M * p ^ s)) := by
        congr 1
        exact Finset.sup_congr rfl fun h hh => hcf' h hh
    _ = max (H.sup fun h => V.v (τ (c' h))) (w ^ (M * p ^ s)) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_finset_sup_eq_max_sup_max _ _ _).symm
    _ = _ := by
        rw [Finset.sup_union, Finset.sup_image, Finset.sup_singleton, hxa]
        rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltGenerators
