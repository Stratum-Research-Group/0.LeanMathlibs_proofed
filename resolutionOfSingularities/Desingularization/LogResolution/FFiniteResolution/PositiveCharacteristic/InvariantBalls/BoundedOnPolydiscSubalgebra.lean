import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma toFun_ne_zero_of_isUnitIn (w : SeminormPoint k K) {b : K} (hb : IsUnitIn w.R b) : w.v b ≠ 0 :=
  fun h0 => ((w.supp b hb.1).mp h0) hb

lemma isBoundedOnPolydisc_one (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) : IsBoundedOnPolydisc w ρ (1 : MvPowerSeries σ K) 1 := by
  have := (h.const (w := w) hρ).1 (1 : K) (one_mem _)
  rwa [map_one, w.one] at this

lemma isBoundedOnPolydisc_pow (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero => simpa using isBoundedOnPolydisc_one h w hρ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact h.mul hρ ih hF

def boundedOnPolydisc (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : PowerSeriesHom k K σ)
    (hk : ∀ c : k, IsBoundedOnPolydisc w ρ (τ (algebraMap k K c)) 1) : Subalgebra k K where
  carrier := {f | IsBoundedOnPolydisc w ρ (τ f) 1}
  mul_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a * b)) 1
    rw [map_mul, ← one_mul (1 : ℝ)]; exact h.mul hρ ha hb
  add_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a + b)) 1
    rw [map_add]; exact (h.add hρ ha hb).1
  algebraMap_mem' c := hk c

lemma isBoundedOnPolydisc_inv_of_isUnitIn (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {b : K}
    (hb : IsUnitIn w.R b) (hB : IsBoundedOnPolydisc w ρ (τ b) (w.v b)) : IsBoundedOnPolydisc w ρ (τ b⁻¹) (w.v b)⁻¹ := by
  have hc : IsUnitIn w.R (constantCoeff (τ b)) := by rw [hτ b]; exact hb
  have h1 := h.inv hρ hc (by rw [hτ b]; exact hB)
  rw [hτ b] at h1
  have e : τ b⁻¹ = (τ b)⁻¹ :=
    (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hτ b]; exact hb.2.1)).mpr
      (by rw [← map_mul, inv_mul_cancel₀ hb.2.1, map_one])
  rw [e]
  exact h1

def awaySubalgebra (S : Subalgebra k K) {j : K} (hj : j ∈ S) : Subalgebra k K where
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

lemma pow_mul_mem_of_le (S : Subalgebra k K) {j : K} (hj : j ∈ S) {a : K} {n M : ℕ} (h : j ^ n * a ∈ S) (hnM : n ≤ M) :
    j ^ M * a ∈ S := by
  have := mul_mem (pow_mem hj (M - n)) h
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnM] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
