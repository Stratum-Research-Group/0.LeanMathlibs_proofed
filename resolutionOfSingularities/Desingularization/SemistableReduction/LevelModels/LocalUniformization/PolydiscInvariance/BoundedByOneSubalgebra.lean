import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma toFun_ne_zero_of_isUnitIn (w : SeminormPoint vk K) {b : K} (hb : IsUnitIn w.R b) : w.v b ≠ 0 :=
  fun h0 => ((w.supp b hb.1).mp h0) hb

lemma isBoundedOnPolydisc_one (h : WeightedBoundProperties vk) (w : SeminormPoint vk K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) : IsBoundedOnPolydisc w ρ (1 : MvPowerSeries σ K) 1 := by
  have := (h.const (w := w) hρ).1 (1 : K) (one_mem _)
  rwa [map_one, w.one] at this

lemma isBoundedOnPolydisc_pow (h : WeightedBoundProperties vk) (w : SeminormPoint vk K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero => simpa using isBoundedOnPolydisc_one h w hρ
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul hρ ih hF

lemma isBoundedOnPolydisc_one_algebraMap (h : WeightedBoundProperties vk) (w : SeminormPoint vk K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : PowerSeriesHom vk K σ) (c : vk.integer) :
    IsBoundedOnPolydisc w ρ (τ (algebraMap vk.integer K c)) 1 := by
  have hv : w.v (algebraMap vk.integer K c) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply vk.integer k K]
    rcases w.triv with h1 | h1
    · rw [h1]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
    · by_cases h0 : algebraMap vk.integer k c = 0
      · rw [h0, map_zero]
        have h2 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
        rw [mul_zero] at h2
        nlinarith [w.nonneg 0]
      · exact (h1 _ h0).le
  have e : τ (algebraMap vk.integer K c) = C (algebraMap vk.integer K c) := by
    rw [IsScalarTower.algebraMap_apply vk.integer k K, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  rw [e]
  exact h.mono ((h.const (w := w) hρ).1 _ (w.R.algebraMap_mem c)) (fun i => ⟨hρ i, le_rfl⟩) hv

def boundedByOneSubalgebra (h : WeightedBoundProperties vk) (w : SeminormPoint vk K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : PowerSeriesHom vk K σ) : Subalgebra vk.integer K where
  carrier := {f | IsBoundedOnPolydisc w ρ (τ f) 1}
  mul_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a * b)) 1
    rw [map_mul, ← one_mul (1 : ℝ)]; exact h.mul hρ ha hb
  add_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a + b)) 1
    rw [map_add]; exact (h.add hρ ha hb).1
  algebraMap_mem' c := isBoundedOnPolydisc_one_algebraMap h w hρ τ c

lemma isBoundedOnPolydisc_inv_of_isUnitIn (h : WeightedBoundProperties vk) (w : SeminormPoint vk K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : PowerSeriesHom vk K σ) (hτ : IsDeformationMap τ) {b : K}
    (hb : IsUnitIn w.R b) (hB : IsBoundedOnPolydisc w ρ (τ b) (w.v b)) : IsBoundedOnPolydisc w ρ (τ b⁻¹) (w.v b)⁻¹ := by
  have hc : IsUnitIn w.R (constantCoeff (τ b)) := by rw [hτ b]; exact hb
  have h1 := h.inv hρ hc (by rw [hτ b]; exact hB)
  rw [hτ b] at h1
  have e : τ b⁻¹ = (τ b)⁻¹ :=
    (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hτ b]; exact hb.2.1)).mpr
      (by rw [← map_mul, inv_mul_cancel₀ hb.2.1, map_one])
  rw [e]; exact h1

def awaySubalgebra (S : Subalgebra vk.integer K) {j : K} (hj : j ∈ S) : Subalgebra vk.integer K where
  carrier := {y | ∃ n : ℕ, j ^ n * y ∈ S}
  mul_mem' {a b} ha hb := by
    obtain ⟨n₁, h₁⟩ := ha; obtain ⟨n₂, h₂⟩ := hb
    refine ⟨n₁ + n₂, ?_⟩
    have := mul_mem h₁ h₂
    rw [pow_add]; convert this using 1; ring
  add_mem' {a b} ha hb := by
    obtain ⟨n₁, h₁⟩ := ha; obtain ⟨n₂, h₂⟩ := hb
    refine ⟨n₁ + n₂, ?_⟩
    have := add_mem (mul_mem (pow_mem hj n₂) h₁) (mul_mem (pow_mem hj n₁) h₂)
    rw [pow_add]; convert this using 1; ring
  algebraMap_mem' c := ⟨0, by rw [pow_zero, one_mul]; exact S.algebraMap_mem c⟩

lemma pow_mul_mem_of_le (S : Subalgebra vk.integer K) {j : K} (hj : j ∈ S) {a : K} {n M : ℕ} (h : j ^ n * a ∈ S) (hnM : n ≤ M) :
    j ^ M * a ∈ S := by
  have := mul_mem (pow_mem hj (M - n)) h
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnM] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
