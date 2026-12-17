import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def HasWeight (i : K →ₐ[k] K') (μ : K') (n : ℤ) (x : K') : Prop := ∃ g, x = i g * μ ^ n

theorem hasWeight_zero (i : K →ₐ[k] K') (μ : K') (n : ℤ) : HasWeight i μ n 0 := ⟨0, by simp⟩

theorem hasWeight_add {i : K →ₐ[k] K'} {μ : K'} {n : ℤ} {x y : K'} (hx : HasWeight i μ n x) (hy : HasWeight i μ n y) :
    HasWeight i μ n (x + y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g + g', by rw [map_add, add_mul]⟩

theorem hasWeight_sub {i : K →ₐ[k] K'} {μ : K'} {n : ℤ} {x y : K'} (hx : HasWeight i μ n x) (hy : HasWeight i μ n y) :
    HasWeight i μ n (x - y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g - g', by rw [map_sub, sub_mul]⟩

theorem hasWeight_mul {i : K →ₐ[k] K'} {μ : K'} (hμ : μ ≠ 0) {n n' : ℤ} {x y : K'} (hx : HasWeight i μ n x)
    (hy : HasWeight i μ n' y) : HasWeight i μ (n + n') (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ]; ring⟩

theorem hasWeight_const_mul {i : K →ₐ[k] K'} {μ : K'} {n : ℤ} {a x : K'} (ha : a ∈ i.range) (hx : HasWeight i μ n x) :
    HasWeight i μ n (a * x) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', hg'⟩ := ha
  have e : a = i g' := hg'.symm
  exact ⟨g' * g, by rw [e, map_mul]; ring⟩

theorem eq_zero_of_hasWeight_of_sum_eq_zero {i : K →ₐ[k] K'} {μ : K'} (hμ : Transcendental i.fieldRange μ) (s : Finset ℤ) (c : ℤ → K')
    (hc : ∀ n ∈ s, HasWeight i μ n (c n)) (h0 : ∑ n ∈ s, c n = 0) : ∀ n ∈ s, c n = 0 := by
  classical
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hμ isAlgebraic_zero
  choose! g hg using hc
  set m : ℤ := -(∑ n ∈ s, |n|) with hm
  have hle : ∀ n ∈ s, m ≤ n := by
    intro n hn
    have h1 : |n| ≤ ∑ n ∈ s, |n| :=
      Finset.single_le_sum (f := fun n => |n|) (fun _ _ => abs_nonneg _) hn
    have h2 := neg_abs_le n
    linarith
  let a : ℤ → i.fieldRange := fun n => ⟨i (g n), ⟨g n, rfl⟩⟩
  let p : Polynomial i.fieldRange := ∑ n ∈ s, Polynomial.C (a n) * Polynomial.X ^ (n - m).toNat
  have hp : Polynomial.aeval μ p = 0 := by
    have : Polynomial.aeval μ p = (∑ n ∈ s, c n) * μ ^ (-m) := by
      simp only [p, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hg n hn]
      have h1 : (μ ^ (n - m).toNat : K') = μ ^ (n - m) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [hle n hn])]
      rw [h1, sub_eq_add_neg, zpow_add₀ hμ0]
      simp [a, mul_assoc]
    rw [this, h0, zero_mul]
  have hp0 : p = 0 := (transcendental_iff.1 hμ) p hp
  intro n hn
  have hcoef := congrArg (fun q => q.coeff (n - m).toNat) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single n] at hcoef
  · simp only [if_true] at hcoef
    have : i (g n) = 0 := by
      have := congrArg (fun x : i.fieldRange => (x : K')) hcoef
      simpa [a] using this
    rw [hg n hn, this, zero_mul]
  · intro n' hn' hne
    rw [if_neg]
    intro h
    apply hne
    have e1 := Int.toNat_of_nonneg (show 0 ≤ n - m by linarith [hle n hn])
    have e2 := Int.toNat_of_nonneg (show 0 ≤ n' - m by linarith [hle n' hn'])
    omega
  · intro h
    exact absurd hn h

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
