import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LinearCoefficient
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroupLawSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscBoundedness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (η : SeminormPoint k K) (hR : η.R = ⊤)
include hR

theorem toFun_mul (a b : K) : η.v (a * b) = η.v a * η.v b :=
  η.mul a (by rw [hR]; trivial) b (by rw [hR]; trivial)

theorem toFun_add_le_max (a b : K) : η.v (a + b) ≤ max (η.v a) (η.v b) :=
  η.add a (by rw [hR]; trivial) b (by rw [hR]; trivial)

theorem toFun_zero : η.v 0 = 0 := (η.supp 0 (by rw [hR]; trivial)).2 (fun h => h.2.1 rfl)

theorem toFun_pos (a : K) (ha : a ≠ 0) : 0 < η.v a := by
  have hne : η.v a ≠ 0 := fun h =>
    ((η.supp a (by rw [hR]; trivial)).1 h) ⟨by rw [hR]; trivial, ha, by rw [hR]; trivial⟩
  exact lt_of_le_of_ne (η.nonneg a) (Ne.symm hne)

theorem toFun_inv (a : K) (ha : a ≠ 0) : η.v a⁻¹ = (η.v a)⁻¹ := by
  have h := toFun_mul η hR a a⁻¹
  rw [mul_inv_cancel₀ ha, η.one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem toFun_pow (a : K) (m : ℕ) : η.v (a ^ m) = η.v a ^ m := by
  induction m with
  | zero => simp [η.one]
  | succ m ih => rw [pow_succ, toFun_mul η hR, ih, pow_succ]

theorem toFun_sum_le {ι : Type} (s : Finset ι) (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, η.v (f i) ≤ B) :
    η.v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero η hR, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (toFun_add_le_max η hR _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exists_ne_zero_toFun_pow_mul_le_one (s0 A : ℝ) (hs0 : 0 < s0) (hs1 : s0 ≤ 1) (hA : 1 ≤ A) :
    ∃ lam : K, lam ≠ 0 ∧ η.v lam ≤ 1 ∧
      ∀ (y : K) (m : ℕ), 2 ≤ m → η.v y * s0 ^ m ≤ A → η.v lam ^ (m - 1) * η.v y ≤ 1 := by
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  by_cases hnt : ∃ t : K, t ≠ 0 ∧ η.v t < 1
  · obtain ⟨t, ht0, ht1⟩ := hnt
    have hb : 0 < s0 ^ 2 / A := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hb ht1
    have hlam : η.v (t ^ N) ≤ s0 ^ 2 / A := by rw [toFun_pow η hR]; exact hN.le
    have hb1 : s0 ^ 2 / A ≤ 1 := by
      rw [div_le_one hA0]
      exact (pow_le_one₀ hs0.le hs1).trans hA
    refine ⟨t ^ N, pow_ne_zero _ ht0, hlam.trans hb1, ?_⟩
    intro y m hm hy
    have hyn : 0 ≤ η.v y := η.nonneg y
    have h1 : η.v (t ^ N) ^ (m - 1) ≤ (s0 ^ 2 / A) ^ (m - 1) :=
      pow_le_pow_left₀ (η.nonneg _) hlam _
    have h2 : (s0 ^ 2 / A) ^ (m - 1) ≤ s0 ^ m / A := by
      rw [div_pow, ← pow_mul]
      have h3 : s0 ^ (2 * (m - 1)) ≤ s0 ^ m := pow_le_pow_of_le_one hs0.le hs1 (by omega)
      have h4 : A ≤ A ^ (m - 1) := le_self_pow₀ hA (by omega)
      calc s0 ^ (2 * (m - 1)) / A ^ (m - 1) ≤ s0 ^ m / A ^ (m - 1) := by gcongr
        _ ≤ s0 ^ m / A := by gcongr
    calc η.v (t ^ N) ^ (m - 1) * η.v y ≤ s0 ^ m / A * η.v y :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hyn
      _ = (η.v y * s0 ^ m) / A := by ring
      _ ≤ A / A := by gcongr
      _ = 1 := div_self hA0.ne'
  · push_neg at hnt
    refine ⟨1, one_ne_zero, by rw [η.one], ?_⟩
    intro y m _ _
    rw [η.one, one_pow, one_mul]
    by_cases hy0 : y = 0
    · rw [hy0, toFun_zero η hR]; exact zero_le_one
    · by_contra hlt
      push_neg at hlt
      have h := hnt y⁻¹ (inv_ne_zero hy0)
      rw [toFun_inv η hR y hy0] at h
      exact absurd h (not_le.2 (inv_lt_one_of_one_lt₀ hlt))

theorem isBoundedOnPolydisc_zero {τ : Type} (ρ : τ → ℝ) (B : ℝ) (hB : 0 ≤ B) : IsBoundedOnPolydisc η ρ (0 : MvPowerSeries τ K) B :=
  ⟨fun d => by rw [map_zero]; exact η.R.zero_mem,
   fun d => by rw [map_zero, toFun_zero η hR, zero_mul]; exact hB⟩

theorem isBoundedOnPolydisc_sum_C_mul_X (hGaussBoundRules : GaussBoundRules k) {ι τ : Type} (s : Finset ι) (a : ι → K) (j : ι → τ) (ρ B : ℝ) (hρ : 0 ≤ ρ)
    (hB : 0 ≤ B) (h : ∀ l ∈ s, η.v (a l) * ρ ≤ B) :
    IsBoundedOnPolydisc η (fun _ => ρ) (∑ l ∈ s, MvPowerSeries.C (a l) * X (j l)) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedOnPolydisc_zero η hR (fun _ => ρ) B hB
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    have h1 : IsBoundedOnPolydisc η (fun _ => ρ) (MvPowerSeries.C (a l) * X (j l)) B :=
      hGaussBoundRules.mono (hGaussBoundRules.mul (fun _ => hρ) ((hGaussBoundRules.const (fun _ => hρ)).1 (a l) (by rw [hR]; trivial))
        ((hGaussBoundRules.const (fun _ => hρ)).2 (j l))) (fun _ => ⟨hρ, le_rfl⟩) (h l (Finset.mem_insert_self _ _))
    exact (hGaussBoundRules.add (fun _ => hρ) h1 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

theorem isBoundedOnPolydisc_of_integral_of_constantCoeff_eq_zero (hGaussBoundRules : GaussBoundRules k) {τ : Type} (F : MvPowerSeries τ K) (hF : ∀ d, η.v (coeff d F) ≤ 1)
    (h0 : constantCoeff F = 0) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : IsBoundedOnPolydisc η (fun _ => ρ) F ρ := by
  refine ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩
  rw [hGaussBoundRules.rp_const]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff_apply, h0, toFun_zero η hR, zero_mul]
    exact hρ0
  · have h1 : 1 ≤ d.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h
      exact hd ((Finsupp.degree_eq_zero_iff d).1 h)
    calc η.v (coeff d F) * ρ ^ d.degree ≤ 1 * ρ ^ 1 :=
          mul_le_mul (hF d) (pow_le_pow_of_le_one hρ0 hρ1 h1) (by positivity) zero_le_one
      _ = ρ := by ring

end

theorem subst_linear_eq_X_of_mul_eq_one {σ : Type} [Fintype σ] [DecidableEq σ] (A B : Matrix σ σ K) (hAB : A * B = 1) (j : σ) :
    subst (fun i => ∑ l, MvPowerSeries.C (B i l) * X l) (∑ i, MvPowerSeries.C (A j i) * X i : MvPowerSeries σ K) = X j := by
  have hS : HasSubst (fun i => ∑ l, MvPowerSeries.C (B i l) * X l : σ → MvPowerSeries σ K) :=
    hasSubst_of_constantCoeff_zero (fun i => by simp)
  rw [← coe_substAlgHom hS, map_sum]
  simp only [map_mul, coe_substAlgHom, subst_C, subst_X hS]
  have key : ∀ l, ∑ i, MvPowerSeries.C (A j i) * (MvPowerSeries.C (B i l) * X l) =
      MvPowerSeries.C ((A * B) j l) * (X l : MvPowerSeries σ K) := by
    intro l
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    ring
  calc ∑ i, MvPowerSeries.C (A j i) * ∑ l, MvPowerSeries.C (B i l) * (X l : MvPowerSeries σ K)
        = ∑ l, ∑ i, MvPowerSeries.C (A j i) * (MvPowerSeries.C (B i l) * X l) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ l, MvPowerSeries.C ((A * B) j l) * X l := Finset.sum_congr rfl fun l _ => key l
    _ = X j := by rw [hAB]; simp [Matrix.one_apply]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscBoundedness
