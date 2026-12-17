import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PointOfValuationOne
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_lt_v_of_isPowerSeriesEval (V : PerfectCompleteValuation p O) {N : ℕ} (F : MvPowerSeries (Fin N) O) (d0 : Fin N →₀ ℕ) (x : ℝ)
    (hx : x < V.v (coeff d0 F)) :
    ∃ a : Fin N → O, (∀ i, V.v (a i) < 1) ∧ ∀ ψ, IsPowerSeriesEval V a ψ → x < V.v (ψ F) := by
  classical
  by_cases hx0 : x < 0
  · exact ⟨fun _ => 0, fun _ => by simp, fun ψ _ => lt_of_lt_of_le hx0 (by positivity)⟩
  push Not at hx0
  obtain ⟨k, hk⟩ : ∃ k, k = ∑ i, d0 i := ⟨_, rfl⟩
  obtain ⟨r, hr0, hr1, hxr⟩ := exists_radius_lt_one x (V.v (coeff d0 F)) k hx0 hx
  let rr : ℝ≥0 := ⟨r, hr0.le⟩
  have hrr1 : rr < 1 := by show r < 1; exact hr1
  have hrr0 : 0 < rr := by show (0 : ℝ) < r; exact hr0
  obtain ⟨ρ, hρ⟩ := V.exists_val rr hrr0 hrr1.le
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ≥0, t0 = V.v (coeff d0 F) * rr ^ k := ⟨_, rfl⟩
  have hxt0 : x < t0 := by
    have : ((t0 : ℝ≥0) : ℝ) = V.v (coeff d0 F) * r ^ k := by rw [ht0]; push_cast; rfl
    rw [this]; exact hxr
  have ht0pos : 0 < t0 := by exact_mod_cast lt_of_le_of_lt hx0 hxt0
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ht0pos hrr1
  have hkn : k < n := by
    by_contra h; push Not at h
    have h1 : rr ^ k ≤ rr ^ n := pow_le_pow_right_of_le_one' hrr1.le h
    have h2 : t0 ≤ rr ^ k := by rw [ht0]; exact mul_le_of_le_one_left zero_le (V.le_one _)
    exact absurd hn (not_lt.mpr (h2.trans h1))
  let B : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
  let D := Finset.Icc (0 : Fin N →₀ ℕ) B
  have memD : ∀ d, d ∈ D ↔ ∀ i, d i ≤ n := by
    intro d; simp [D, B, Finsupp.le_def]
  have hd0D : d0 ∈ D := (memD d0).2 fun i => by
    have := Finset.single_le_sum (f := fun j => d0 j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let f : (Fin N →₀ ℕ) → ℝ≥0 := fun d => V.v (coeff d F) * rr ^ (∑ i, d i)
  obtain ⟨M, hM⟩ : ∃ M, M = D.sup f := ⟨_, rfl⟩
  have hM0 : t0 ≤ M := by rw [hM, ht0, hk]; exact Finset.le_sup (f := f) hd0D
  have hM1 : M ≤ 1 := by
    rw [hM]; exact Finset.sup_le fun d _ => mul_le_one' (V.le_one _) (pow_le_one' hrr1.le _)
  have hMpos : 0 < M := ht0pos.trans_le hM0
  obtain ⟨γ, hγ⟩ := V.exists_val M hMpos hM1
  have hdiv : ∀ d, ∃ e : O, d ∈ D → coeff d F * ρ ^ (∑ i, d i) = γ * e := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨e, he⟩ := V.dvd_of_le (coeff d F * ρ ^ (∑ i, d i)) γ (by
        rw [hγ, map_mul, map_pow, hρ, hM]; exact Finset.le_sup (f := f) hd)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose b hb using hdiv
  obtain ⟨ds, hdsD, hds⟩ := Finset.exists_mem_eq_sup D ⟨d0, hd0D⟩ f
  have hbds : V.v (b ds) = 1 := by
    have e1 := congrArg V.v (hb ds hdsD)
    rw [map_mul, map_mul, map_pow, hρ, hγ] at e1
    have e2 : f ds = M := by rw [hM, hds]
    change f ds = M * V.v (b ds) at e1
    rw [e2] at e1
    exact mul_left_cancel₀ hMpos.ne' (e1.symm.trans (mul_one M).symm)
  let G : MvPolynomial (Fin N) O := ∑ d ∈ D, MvPolynomial.monomial d (b d)
  have hG : G.coeff ds = b ds := by
    simp [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hdsD]
  obtain ⟨u, hu⟩ := exists_v_eval_eq_one V G ds (by rw [hG]; exact hbds)
  refine ⟨fun i => ρ * u i, fun i => ?_, fun ψ hψ => ?_⟩
  · rw [map_mul, hρ]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one _)) hrr1
  obtain ⟨hX, hC, hord⟩ := hψ
  let Hp : MvPolynomial (Fin N) O := ∑ d ∈ D, MvPolynomial.monomial d (coeff d F)
  have hH : ψ (Hp : MvPowerSeries (Fin N) O) = γ * MvPolynomial.eval u G := by
    rw [apply_coe_eq_eval _ ψ hX hC]
    simp only [Hp, G, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [eval_const_mul_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, ← mul_assoc,
      mul_comm (ρ ^ _) (coeff d F), hb d hd, mul_assoc]
  have hHv : V.v (ψ (Hp : MvPowerSeries (Fin N) O)) = M := by rw [hH, map_mul, hγ, hu, mul_one]
  have hcoH : ∀ d, coeff d (Hp : MvPowerSeries (Fin N) O) = if d ∈ D then coeff d F else 0 := by
    intro d; rw [MvPolynomial.coeff_coe]; simp [Hp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hT : ∀ d : Fin N →₀ ℕ, ∑ i, d i < n + 1 → coeff d (F - (Hp : MvPowerSeries (Fin N) O)) = 0 := by
    intro d hd
    have hdD : d ∈ D := (memD d).2 fun i => by
      have := Finset.single_le_sum (f := fun j => d j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [map_sub, hcoH, if_pos hdD, sub_self]
  have hTv : V.v (ψ (F - (Hp : MvPowerSeries (Fin N) O))) < M := by
    calc V.v (ψ (F - (Hp : MvPowerSeries (Fin N) O)))
        ≤ (Finset.univ.sup fun i => V.v (ρ * u i)) ^ (n + 1) := hord _ _ hT
      _ ≤ rr ^ (n + 1) := pow_le_pow_left₀ zero_le (Finset.sup_le fun i _ => by
          rw [map_mul, hρ]; exact mul_le_of_le_one_right zero_le (V.le_one _)) _
      _ ≤ rr ^ n := pow_le_pow_right_of_le_one' hrr1.le (Nat.le_succ n)
      _ < t0 := hn
      _ ≤ M := hM0
  have hsplit : ψ F = ψ (Hp : MvPowerSeries (Fin N) O) + ψ (F - (Hp : MvPowerSeries (Fin N) O)) := by
    rw [← map_add]; congr 1; ring
  have hv : V.v (ψ F) = M := by
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (by rw [hHv]; exact hTv), hHv]
  rw [hv]
  exact lt_of_lt_of_le hxt0 (by exact_mod_cast hM0)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
