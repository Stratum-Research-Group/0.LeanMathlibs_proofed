import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.WeightedLeadingTerms
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma toFun_ne_zero_of_isUnitIn (w : Desingularization.LogRegularModels.SeminormPoint k K) {b : K} (hb : Desingularization.LogRegularModels.IsUnitIn w.R b) : w.v b ≠ 0 :=
  fun h0 => ((w.supp b hb.1).mp h0) hb

lemma isBoundedOnPolydisc_one (h : WeightedBoundProperties k) (w : Desingularization.LogRegularModels.SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) : IsBoundedOnPolydisc w ρ (1 : MvPowerSeries σ K) 1 := by
  have := (h.const (w := w) hρ).1 (1 : K) (one_mem _)
  rwa [map_one, w.one] at this

lemma isBoundedOnPolydisc_pow (h : WeightedBoundProperties k) (w : Desingularization.LogRegularModels.SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero => simpa using isBoundedOnPolydisc_one h w hρ
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul hρ ih hF

lemma isBoundedOnPolydisc_algebraMap (h : WeightedBoundProperties k) (w : Desingularization.LogRegularModels.SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : SeriesAlgHom k K σ) (c : k) :
    IsBoundedOnPolydisc w ρ (τ (algebraMap k K c)) 1 := by
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  exact h.mono ((h.const (w := w) hρ).1 _ (w.R.algebraMap_mem c)) (fun i => ⟨hρ i, le_rfl⟩) (w.triv c)

def boundedOnPolydisc (h : WeightedBoundProperties k) (w : Desingularization.LogRegularModels.SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : SeriesAlgHom k K σ) : Subalgebra k K where
  carrier := {f | IsBoundedOnPolydisc w ρ (τ f) 1}
  mul_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a * b)) 1
    rw [map_mul, ← one_mul (1 : ℝ)]; exact h.mul hρ ha hb
  add_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a + b)) 1
    rw [map_add]; exact (h.add hρ ha hb).1
  algebraMap_mem' c := isBoundedOnPolydisc_algebraMap h w hρ τ c

lemma isBoundedOnPolydisc_inv (h : WeightedBoundProperties k) (w : Desingularization.LogRegularModels.SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : SeriesAlgHom k K σ) (hτ : IsDeformation τ) {b : K}
    (hb : Desingularization.LogRegularModels.IsUnitIn w.R b) (hB : IsBoundedOnPolydisc w ρ (τ b) (w.v b)) : IsBoundedOnPolydisc w ρ (τ b⁻¹) (w.v b)⁻¹ := by
  have hc : Desingularization.LogRegularModels.IsUnitIn w.R (constantCoeff (τ b)) := by rw [hτ b]; exact hb
  have h1 := h.inv hρ hc (by rw [hτ b]; exact hB)
  rw [hτ b] at h1
  have e : τ b⁻¹ = (τ b)⁻¹ :=
    (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hτ b]; exact hb.2.1)).mpr
      (by rw [← map_mul, inv_mul_cancel₀ hb.2.1, map_one])
  rw [e]; exact h1

def localizationAway (S : Subalgebra k K) {j : K} (hj : j ∈ S) : Subalgebra k K where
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

lemma pow_mul_mem_of_pow_mul_mem_of_le (S : Subalgebra k K) {j : K} (hj : j ∈ S) {a : K} {n M : ℕ} (h : j ^ n * a ∈ S) (hnM : n ≤ M) :
    j ^ M * a ∈ S := by
  have := mul_mem (pow_mem hj (M - n)) h
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnM] at this

end Desingularization.SemistableReduction.CubeTranslations.WeightedLeadingTerms
