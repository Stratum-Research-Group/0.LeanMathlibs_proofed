import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerSpanMembership
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.SeminormEstimates
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) : P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  have hxy : x * y ∈ P.R := mul_mem hx hy
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hxy, dif_pos hx, dif_pos hy]
  have e : (⟨x * y, hxy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_mul, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_add_le_max (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) : P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  have hxy : x + y ∈ P.R := add_mem hx hy
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hxy, dif_pos hx, dif_pos hy]
  have e : (⟨x + y, hxy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [e, map_add]
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.2.2.1 (P.η ⟨x, hx⟩) (P.η ⟨y, hy⟩)
  exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_zero (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) : P.seminorm 0 = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (zero_mem P.R)]
  have e : (⟨0, zero_mem P.R⟩ : P.R) = 0 := rfl
  rw [e, map_zero]
  have := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.2.2.2.1 0).2 rfl
  exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_neg (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) {x : K} (hx : x ∈ P.R) : P.seminorm (-x) = P.seminorm x := by
  have h1 : P.seminorm ((-1) * x) = P.seminorm (-1) * P.seminorm x := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (neg_mem (one_mem _)) hx
  have h2 : P.seminorm ((-1) * (-1)) = P.seminorm (-1) * P.seminorm (-1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (neg_mem (one_mem _)) (neg_mem (one_mem _))
  have h3 : P.seminorm 1 = 1 := by
    have h4 : P.seminorm (1 * 1) = P.seminorm 1 * P.seminorm 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (one_mem _) (one_mem _)
    rw [mul_one] at h4
    have hne : P.seminorm 1 ≠ 0 := by
      intro h0
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm at h0
      rw [dif_pos (one_mem P.R)] at h0
      have e : (⟨1, one_mem P.R⟩ : P.R) = 1 := rfl
      rw [e, map_one] at h0
      have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.1
      have := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.2.2.2.1 1).1 (by exact_mod_cast h0)
      exact one_ne_zero this
    have : P.seminorm 1 * (P.seminorm 1 - 1) = 0 := by rw [mul_sub, ← h4]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  have hm1 : P.seminorm (-1) = 1 := by
    rw [neg_one_mul, neg_neg, h3] at h2
    have h0 : 0 ≤ P.seminorm (-1) := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; split_ifs <;> simp
    nlinarith
  rw [neg_one_mul] at h1
  rw [h1, hm1, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_nonneg (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (x : K) : 0 ≤ P.seminorm x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_sum_lt (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ P.R) {B : ℝ}
    (hB : 0 < B) (h : ∀ i ∈ s, P.seminorm (f i) < B) : P.seminorm (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_zero]; exact hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : ∑ i ∈ s, f i ∈ P.R := sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_add_le_max P (hf a (Finset.mem_insert_self a s)) hs) (max_lt ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
end

section
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_pow (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) {x : K} (hx : x ∈ P.R) (k : ℕ) : P.seminorm (x ^ k) = P.seminorm x ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have h4 : P.seminorm (1 * 1) = P.seminorm 1 * P.seminorm 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (one_mem _) (one_mem _)
    have hne : P.seminorm 1 ≠ 0 := by
      intro h0
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm at h0
      rw [dif_pos (one_mem P.R)] at h0
      have e : (⟨1, one_mem P.R⟩ : P.R) = 1 := rfl
      rw [e, map_one] at h0
      have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.1
      have := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.2.2.2.1 1).1 (by exact_mod_cast h0)
      exact one_ne_zero this
    rw [mul_one] at h4
    have : P.seminorm 1 * (P.seminorm 1 - 1) = 0 := by rw [mul_sub, ← h4]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  | succ k ih => rw [pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (pow_mem hx k) hx, ih, pow_succ]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminormBall (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (R : Subalgebra Λ K) (hR : ∀ x ∈ R, x ∈ P.R) (hle : ∀ x ∈ R, P.seminorm x ≤ 1) (c : ℝ)
    (hc0 : 0 ≤ c) (k : ℕ) : Submodule R K where
  carrier := {x | x ∈ R ∧ P.seminorm x ≤ c ^ k}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨add_mem hx hy, le_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_add_le_max P (hR x hx) (hR y hy)) (max_le hx' hy')⟩
  zero_mem' := ⟨zero_mem R, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_zero]; positivity⟩
  smul_mem' := by
    rintro r x ⟨hx, hx'⟩
    show r • x ∈ R ∧ P.seminorm (r • x) ≤ c ^ k
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨mul_mem r.2 hx, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (hR _ r.2) (hR x hx)]
    calc P.seminorm r * P.seminorm x ≤ 1 * c ^ k := mul_le_mul (hle _ r.2) hx' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_nonneg P x) zero_le_one
      _ = c ^ k := one_mul _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.mem_seminormBall (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (R : Subalgebra Λ K) (hR : ∀ x ∈ R, x ∈ P.R) (hle : ∀ x ∈ R, P.seminorm x ≤ 1) (c : ℝ)
    (hc0 : 0 ≤ c) (k : ℕ) (x : K) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminormBall P R hR hle c hc0 k ↔ x ∈ R ∧ P.seminorm x ≤ c ^ k := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.span_pow_le_seminormBall (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (R : Subalgebra Λ K) (hR : ∀ x ∈ R, x ∈ P.R) (hle : ∀ x ∈ R, P.seminorm x ≤ 1)
    (T : Finset K) (hT : ∀ f ∈ T, f ∈ R) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ f ∈ T, P.seminorm f ≤ c) (k : ℕ) :
    (Submodule.span R (T : Set K)) ^ k ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminormBall P R hR hle c hc0 k := by
  induction k with
  | zero =>
    rw [pow_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.mem_seminormBall, pow_zero]
    exact ⟨y.2, hle _ y.2⟩
  | succ k ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun m hm n hn => ?_
    have hm' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.mem_seminormBall P R hR hle c hc0 k m).1 (ih hm)
    have hn' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.mem_seminormBall P R hR hle c hc0 1 n).1 ((Submodule.span_le.2 (fun f hf =>
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.mem_seminormBall P R hR hle c hc0 1 f).2 ⟨hT f hf, by rw [pow_one]; exact hc f hf⟩)) hn)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.mem_seminormBall]
    refine ⟨mul_mem hm'.1 hn'.1, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (hR _ hm'.1) (hR _ hn'.1), pow_succ]
    exact mul_le_mul hm'.2 (by simpa using hn'.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_nonneg P n) (pow_nonneg hc0 k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_le_pow_of_mem_integralClosure (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (R : Subalgebra Λ K) (hR : ∀ x ∈ R, x ∈ P.R) (hle : ∀ x ∈ R, P.seminorm x ≤ 1)
    (T : Finset K) (hT : ∀ f ∈ T, f ∈ R) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ f ∈ T, P.seminorm f ≤ c) (d : ℕ) (h : K)
    (hh : h ∈ R) (hi : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R (T : Set K) ^ d : Submodule R K) : Set K)) :
    P.seminorm h ≤ c ^ d := by
  obtain ⟨n, cf, hn, hcf, heq⟩ := hi
  have hci : ∀ i, cf i ∈ R ∧ P.seminorm (cf i) ≤ c ^ (d * i) := fun i => by
    have := hcf i
    rw [Submodule.span_eq, ← pow_mul] at this
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.mem_seminormBall P R hR hle c hc0 _ _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.span_pow_le_seminormBall P R hR hle T hT c hc0 hc (d * i) this)
  by_contra hlt
  push Not at hlt
  have hpos : 0 < P.seminorm h := lt_of_le_of_lt (pow_nonneg hc0 d) hlt
  have hsum : P.seminorm (∑ i ∈ Finset.range n, cf (n - i) * h ^ i) < P.seminorm h ^ n := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_sum_lt P _ _ (fun i _ => hR _ (mul_mem (hci _).1 (pow_mem hh i))) (pow_pos hpos n)
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_mul P (hR _ (hci _).1) (hR _ (pow_mem hh i)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_pow P (hR _ hh)]
    calc P.seminorm (cf (n - i)) * P.seminorm h ^ i ≤ c ^ (d * (n - i)) * P.seminorm h ^ i :=
          mul_le_mul_of_nonneg_right (hci _).2 (pow_nonneg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_nonneg P h) i)
      _ < P.seminorm h ^ (n - i) * P.seminorm h ^ i := by
          apply mul_lt_mul_of_pos_right _ (pow_pos hpos i)
          rw [pow_mul]; exact pow_lt_pow_left₀ hlt (pow_nonneg hc0 d) (by omega)
      _ = P.seminorm h ^ n := by rw [← pow_add]; congr 1; omega
  have e : h ^ n = -∑ i ∈ Finset.range n, cf (n - i) * h ^ i := eq_neg_of_add_eq_zero_left heq
  have := congrArg P.seminorm e
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_neg P (sum_mem fun i _ => hR _ (mul_mem (hci _).1 (pow_mem hh i))), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.seminorm_pow P (hR _ hh)] at this
  linarith
end

section
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y < 1 ↔ V.v (WittVector.constantCoeff y) < 1 := by
  refine ⟨fun hu => ?_, fun hv => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_lt_one_of_v_constantCoeff_lt_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ y hv⟩
  by_contra hv
  push Not at hv
  have hv1 : V.v (y.coeff 0) = 1 :=
    le_antisymm (V.le_one _) (by rwa [WittVector.constantCoeff_apply] at hv)
  obtain ⟨hT, hmul, hadd, -, -, hle1, -, -, -, -, hp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h1 : y - WittVector.teichmuller p (y.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
  have e : WittVector.teichmuller p (y.coeff 0) = y + -(z * p) := by rw [hz]; ring
  have h2 := hadd y (-(z * p))
  rw [← e, hT, hv1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.untiltNorm_neg V hξ, hmul] at h2
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ z * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hle1 z)) hp
  exact absurd h2 (not_le.2 (max_lt hu h3))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.valuation_constantCoeff_lt_one_iff_of_sub {x y : WittVector p O} (h : V.v (WittVector.constantCoeff (x - y)) < 1) :
    V.v (WittVector.constantCoeff x) < 1 ↔ V.v (WittVector.constantCoeff y) < 1 := by
  rw [map_sub] at h
  constructor
  · intro hx
    have e : WittVector.constantCoeff y = WittVector.constantCoeff x -
        (WittVector.constantCoeff x - WittVector.constantCoeff y) := by ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx h)
  · intro hy
    have e : WittVector.constantCoeff x = WittVector.constantCoeff y +
        (WittVector.constantCoeff x - WittVector.constantCoeff y) := by ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hy h)
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.SeminormEstimates
