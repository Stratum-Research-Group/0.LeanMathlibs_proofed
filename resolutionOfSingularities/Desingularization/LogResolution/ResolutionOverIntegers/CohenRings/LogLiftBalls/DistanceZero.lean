import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedSpanVanishing

open NNReal WittVector Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_eq_zero_of_mem_span (V : PerfectCompleteValuation p O) {ξ x : WittVector p O}
    (hx : x ∈ Ideal.span {ξ}) :
    untiltNorm V ξ x = 0 := by
  apply le_antisymm _ bot_le
  have hm : (0 : O) ∈ {c : O | x ∈ Ideal.span
      ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))} :=
    Ideal.span_mono (Set.subset_insert _ _) hx
  unfold untiltNorm
  calc sInf _ ≤ V.v 0 := csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hm)
    _ = 0 := map_zero _

theorem coeff_algebraMap_mul {n : ℕ} (m : Fin n →₀ ℕ) (a : WittVector p O)
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries.coeff m (algebraMap (WittVector p O) _ a * g) =
      a * MvPowerSeries.coeff m g := by
  rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C_mul, mul_comm]

theorem exists_ne_zero_le_valuation_lt_one (V : PerfectCompleteValuation p O) (π₀ : O) (hπ : V.v π₀ < 1) :
    ∃ ϖ : O, ϖ ≠ 0 ∧ V.v π₀ ≤ V.v ϖ ∧ V.v ϖ < 1 := by
  set r : ℝ≥0 := max (V.v π₀) (1 / 2) with hr
  have h0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : r < 1 := max_lt hπ (by norm_num)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val r h0 h1.le
  refine ⟨ϖ, fun h => ?_, hϖ ▸ le_max_left _ _, hϖ ▸ h1⟩
  rw [h, map_zero] at hϖ
  exact h0.ne hϖ

theorem mem_span_of_teichmuller_pow_mul_mem (V : PerfectCompleteValuation p O) {n : ℕ} (hG : GaussQuotTeichmullerTorsionFree V n) {π₀ ϖ : O}
    {h : MvPowerSeries (Fin n) (WittVector p O)} (hπ : V.v π₀ < 1) (hϖ : ϖ ≠ 0)
    (hle : V.v π₀ ≤ V.v ϖ) :
    ∀ (k : ℕ) (g : MvPowerSeries (Fin n) (WittVector p O)),
      algebraMap (WittVector p O) _ (WittVector.teichmuller p ϖ) ^ k * g ∈
        Ideal.span {distinguishedPowerSeries π₀ h} → g ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
  intro k
  induction k with
  | zero => intro g hg; simpa using hg
  | succ k ih =>
    intro g hg
    apply ih
    apply hG π₀ ϖ h _ hπ hϖ hle
    rw [← mul_assoc, ← pow_succ']
    exact hg

theorem mem_span_distinguishedPowerSeries_of_forall_mem (V : PerfectCompleteValuation p O) {n : ℕ} (hG : GaussQuotTeichmullerTorsionFree V n) (hA : WittIsAdicComplete V) {π₀ ϖ : O}
    {h f : MvPowerSeries (Fin n) (WittVector p O)} (hπ : V.v π₀ < 1) (hϖ : ϖ ≠ 0)
    (hle : V.v π₀ ≤ V.v ϖ)
    (hlt : V.v ϖ < 1)
    (hf : ∀ k : ℕ, f ∈ Ideal.span
      ({algebraMap (WittVector p O) _ (WittVector.teichmuller p ϖ) ^ k, distinguishedPowerSeries π₀ h} :
      Set (MvPowerSeries (Fin n) (WittVector p O)))) :
    f ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
  set T := algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
    (WittVector.teichmuller p ϖ) with hT
  set Φ := distinguishedPowerSeries π₀ h with hΦ
  have hstep : ∀ (k : ℕ) (W : MvPowerSeries (Fin n) (WittVector p O)),
      (∃ Y, f - Φ * W = T ^ k * Y) →
      ∃ u Y', f - Φ * (W + T ^ k * u) = T ^ (k + 1) * Y' := by
    rintro k W ⟨Y, hY⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hf (k + 1))
    have hm : T ^ k * (Y - T * a) ∈ Ideal.span {Φ} := by
      apply Ideal.mem_span_singleton'.2 ⟨b - W, ?_⟩
      linear_combination hY + hab
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_teichmuller_pow_mul_mem V hG hπ hϖ hle k _ hm)
    exact ⟨c, a, by linear_combination hY - T ^ k * hc⟩
  choose! U Y' hU using hstep
  let Ws : ℕ → MvPowerSeries (Fin n) (WittVector p O) := fun k =>
    Nat.rec (motive := fun _ => MvPowerSeries (Fin n) (WittVector p O)) 0
      (fun k w => w + T ^ k * U k w) k
  have hWs : ∀ k, Ws (k + 1) = Ws k + T ^ k * U k (Ws k) := fun k => rfl
  have hinv : ∀ k, ∃ Y, f - Φ * Ws k = T ^ k * Y := by
    intro k
    induction k with
    | zero => exact ⟨f, by simp [Ws]⟩
    | succ k ih => exact ⟨_, by rw [hWs]; exact hU k (Ws k) ih⟩
  set t := WittVector.teichmuller p ϖ with ht
  have hcoeff : ∀ (m : Fin n →₀ ℕ) (k : ℕ) (g : MvPowerSeries (Fin n) (WittVector p O)),
      t ^ k ∣ MvPowerSeries.coeff m (T ^ k * g) := by
    intro m k g
    rw [hT, ← map_pow (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))),
      coeff_algebraMap_mul]
    exact dvd_mul_right _ _
  have hd : ∀ (m : Fin n →₀ ℕ) (k l : ℕ), k ≤ l →
      t ^ k ∣ MvPowerSeries.coeff m (Ws l) - MvPowerSeries.coeff m (Ws k) := by
    intro m k l hkl
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
      rw [hWs, map_add, show MvPowerSeries.coeff m (Ws l)
          + MvPowerSeries.coeff m (T ^ l * U l (Ws l))
        - MvPowerSeries.coeff m (Ws k) =
          (MvPowerSeries.coeff m (Ws l) - MvPowerSeries.coeff m (Ws k))
        + MvPowerSeries.coeff m (T ^ l * U l (Ws l)) by ring]
      exact dvd_add ih ((pow_dvd_pow _ hkl).trans (hcoeff m l _))
  have hc := hA ϖ hϖ hlt
  have hlim : ∀ m : Fin n →₀ ℕ, ∃ L : WittVector p O, ∀ k,
      t ^ k ∣ MvPowerSeries.coeff m (Ws k) - L := by
    intro m
    obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec (f := fun k => MvPowerSeries.coeff m (Ws k))
      (fun {k l} hkl => by
        rw [SModEq.sub_mem, UntiltNormalForm.mem_span_pow_smul_top_iff_pow_dvd]
        exact (dvd_sub_comm).1 (hd m k l hkl))
    refine ⟨L, fun k => ?_⟩
    have := hL k
    rwa [SModEq.sub_mem, UntiltNormalForm.mem_span_pow_smul_top_iff_pow_dvd] at this
  choose L hL using hlim
  let W : MvPowerSeries (Fin n) (WittVector p O) := L
  have hWc : ∀ m, MvPowerSeries.coeff m W = L m := fun m => rfl
  have h0 : f - Φ * W = 0 := by
    refine MvPowerSeries.ext fun m => ?_
    rw [map_zero]
    apply hc.toIsHausdorff.haus
    intro k
    rw [SModEq.sub_mem, sub_zero, UntiltNormalForm.mem_span_pow_smul_top_iff_pow_dvd]
    obtain ⟨Y, hY⟩ := hinv k
    rw [show f - Φ * W = (f - Φ * Ws k) + Φ * (Ws k - W) by ring, map_add, hY]
    refine dvd_add (hcoeff m k Y) ?_
    classical
    rw [MvPowerSeries.coeff_mul]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    rw [map_sub, hWc]
    exact hL q.2 k
  exact Ideal.mem_span_singleton'.2 ⟨W, by rw [mul_comm]; exact (sub_eq_zero.1 h0).symm⟩

theorem untiltNorm_lt_one_of_valuation_coeff_zero_lt_one (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (x : WittVector p O)
    (hx : V.v (x.coeff 0) < 1) : untiltNorm V ξ x < 1 := by
  obtain ⟨z, hz⟩ := UntiltNormalForm.exists_eq_teichmuller_add_p_mul x
  have hN' := hN ξ hξ
  rw [hz]
  refine lt_of_le_of_lt (hN'.2.2.1 _ _) (max_lt ?_ ?_)
  · rw [hN'.1]; exact hx
  · rw [hN'.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right bot_le (hN'.2.2.2.2.2.1 z))
      hN'.2.2.2.2.2.2.2.2.2.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedSpanVanishing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedSpanVanishing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem memSpanOfVanishesOnBall_of_wittIsAdicComplete (V : PerfectCompleteValuation p O) (n : ℕ) (hW : WindowLemmaUnitBall V n) (hG : GaussQuotTeichmullerTorsionFree V n)
    (hA : WittIsAdicComplete V) : MemSpanOfVanishesOnBall V n := by
  intro π₀ h f hπ hf
  obtain ⟨ϖ, hϖ0, hle, hlt⟩ := exists_ne_zero_le_valuation_lt_one V π₀ hπ
  apply mem_span_distinguishedPowerSeries_of_forall_mem V hG hA hπ hϖ0 hle hlt
  intro k
  have hk : ϖ ^ k ≠ 0 := by
    intro h0
    have := congrArg V.v h0
    rw [map_pow, map_zero] at this
    exact (pow_pos (pos_iff_ne_zero.2 fun h1 => hϖ0 (V.eq_zero _ h1)) k).ne' this
  have := hW π₀ h f (ϖ ^ k) hπ hk fun ε ψ hψ => by
    rw [untiltNorm_eq_zero_of_mem_span V (hf ε ψ hψ)]
    exact bot_le
  rwa [map_pow, map_pow] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
