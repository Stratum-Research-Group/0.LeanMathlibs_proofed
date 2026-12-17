import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.FrobeniusPowerSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.PowerSuprema
section

open NNReal

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_power_sup_eq_finset_sup (n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ)
    (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) (hγ0 : ∀ i ∉ C.xs, γ i = 0) (H : Finset S) (M : ℕ) :
    ∃ (q : ℕ) (T' : Finset S), 0 < q ∧ (∏ i, C.coord i ^ C.α i) ^ (M * q) ∈ T' ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
        ∀ (τ : S →+* O) (jτ : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ →
        (max (H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ γ i)) h) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ M)) ^ q =
          T'.sup fun t => V.v (τ t) := by
  classical
  choose sf cf hcf using fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_frobenius_power_sup_eq (p := p) n S C h M γ hγ1 hγ0
  set s := H.sup sf with hs
  let c' : S → Finset S := fun h => (cf h).image fun x => x ^ (p ^ (s - sf h))
  let xa : S := ∏ i, C.coord i ^ C.α i
  refine ⟨p ^ s, H.biUnion c' ∪ {xa ^ (M * p ^ s)}, pow_pos hp.out.pos s,
    Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
  intro O _ _ _ V hac τ jτ hτ hjτ
  set w := V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) with hw
  set u := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ γ i)) h with hu
  have hQ : p ^ s ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hcf' : ∀ h ∈ H, max (u h ^ p ^ s) (w ^ (M * p ^ s)) =
      max ((c' h).sup fun t => V.v (τ t)) (w ^ (M * p ^ s)) := by
    intro h hh
    have hle : sf h ≤ s := Finset.le_sup hh
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have e1 := hcf h O V hac τ jτ hτ hjτ
    have hc' : (c' h).sup (fun t => V.v (τ t)) = ((cf h).sup fun t => V.v (τ t)) ^ (p ^ k) := by
      simp only [c', Finset.sup_image]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.finset_sup_pow _ _ (pow_ne_zero _ hp.out.ne_zero)]
      refine Finset.sup_congr rfl fun x _ => ?_
      simp only [Function.comp, map_pow, hk, Nat.add_sub_cancel_left]
    have e2 : max (u h ^ p ^ sf h) (w ^ (M * p ^ sf h)) =
        max ((cf h).sup fun t => V.v (τ t)) (w ^ (M * p ^ sf h)) := by
      have := e1; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← pow_mul] at this; exact this
    rw [hc', hk, pow_add, ← mul_assoc, pow_mul w, pow_mul (u h), ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, e2]
  have hxa : V.v (τ (xa ^ (M * p ^ s))) = w ^ (M * p ^ s) := by
    simp only [xa, map_pow, map_prod, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer]
  calc (max (H.sup u) (w ^ M)) ^ p ^ s
      = max (H.sup fun h => max (u h ^ p ^ s) (w ^ (M * p ^ s))) (w ^ (M * p ^ s)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_finset_sup_eq_max_sup_max, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.finset_sup_pow _ _ hQ, ← pow_mul]
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← pow_mul]
    _ = max (H.sup fun h => max ((c' h).sup fun t => V.v (τ t)) (w ^ (M * p ^ s))) (w ^ (M * p ^ s)) := by
        congr 1
        exact Finset.sup_congr rfl fun h hh => hcf' h hh
    _ = max (H.sup fun h => (c' h).sup fun t => V.v (τ t)) (w ^ (M * p ^ s)) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_finset_sup_eq_max_sup_max _ _ _).symm
    _ = _ := by
        rw [Finset.sup_union, Finset.sup_biUnion, Finset.sup_singleton, hxa]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.PowerSuprema
