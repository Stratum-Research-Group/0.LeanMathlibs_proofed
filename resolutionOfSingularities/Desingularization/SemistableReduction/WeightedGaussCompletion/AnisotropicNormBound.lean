import Desingularization.SemistableReduction.WeightedGaussCompletion.DistanceToSubfield
import Desingularization.SemistableReduction.AdditivePolynomials.UltralimitOrthonormality
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

theorem norm_pow_le_norm_sum_of_isAnisotropic (p : ℕ) [hp : Fact p.Prime] {M : Type u} [NormedField M] [IsUltrametricDist M]
    (P : Subfield M) (perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P, ‖x‖ = ρ) {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hA : IsAnisotropic p d α) (αt : Fin r → normValuationSubring M)
    (hαt : ∀ l, IsLocalRing.residue (normValuationSubring M) (αt l) = α l (d l))
    (x : Fin r → M) (l₀ : Fin r) :
    ‖x l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, (αt l : M) * x l ^ p ^ d l‖ := by
  obtain ⟨l₁, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun l => ‖x l‖ ^ p ^ d l)
    ⟨l₀, Finset.mem_univ _⟩
  set lam := ‖x l₁‖ ^ p ^ d l₁ with hlam
  have h0 : ‖x l₀‖ ^ p ^ d l₀ ≤ lam := hmax l₀ (Finset.mem_univ _)
  rcases (pow_nonneg (norm_nonneg (x l₁)) (p ^ d l₁)).eq_or_lt with hz | hpos
  · have hl0 : lam = 0 := by rw [hlam]; exact hz.symm
    rw [hl0] at h0; exact h0.trans (norm_nonneg _)
  obtain ⟨π, hπP, hπ⟩ := onto lam hpos.le
  have hπ0 : π ≠ 0 := by intro h; rw [h, norm_zero] at hπ; linarith
  choose ρ hρP hρ using fun l => exists_mem_pow_pow_eq_of_exists_pow_eq p P perf (d l) π hπP
  have hρ0 : ∀ l, ρ l ≠ 0 := fun l h => hπ0 (by rw [← hρ l, h, zero_pow (pow_ne_zero _ hp.out.ne_zero)])
  have hρn : ∀ l, ‖ρ l‖ ^ p ^ d l = lam := fun l => by rw [← norm_pow, hρ l, hπ]
  set y : Fin r → M := fun l => x l / ρ l with hy
  have hyn : ∀ l, ‖y l‖ ^ p ^ d l = ‖x l‖ ^ p ^ d l / lam := fun l => by
    rw [hy]; simp only; rw [norm_div, div_pow, hρn]
  have hy1 : ∀ l, ‖y l‖ ≤ 1 := fun l => by
    have : ‖y l‖ ^ p ^ d l ≤ 1 := by
      rw [hyn, div_le_one hpos]; exact hmax l (Finset.mem_univ _)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 this
  have hy1' : ‖y l₁‖ = 1 := by
    have : ‖y l₁‖ ^ p ^ d l₁ = 1 := by rw [hyn, div_self hpos.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 this
  let yO : Fin r → normValuationSubring M := fun l => ⟨y l, mem_normValuationSubring_iff.2 (hy1 l)⟩
  let w : normValuationSubring M := ∑ l, αt l * yO l ^ p ^ d l
  have hw : (normValuationSubring M).subtype w = ∑ l, (αt l : M) * y l ^ p ^ d l := by
    simp only [w, map_sum, map_mul, map_pow]; rfl
  have hsum : ∑ l, (αt l : M) * x l ^ p ^ d l = π * (normValuationSubring M).subtype w := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : x l = ρ l * y l := by rw [hy]; simp only; field_simp [hρ0 l]
    rw [this, mul_pow, hρ l]; ring
  have hres : IsLocalRing.residue (normValuationSubring M) w ≠ 0 := by
    intro h
    have h2 : ∑ l, α l (d l) * (IsLocalRing.residue (normValuationSubring M) (yO l)) ^ p ^ d l = 0 := by
      rw [← h]; simp only [w, map_sum, map_mul, map_pow, hαt]
    have := congrFun (hA _ h2) l₁
    rw [Pi.zero_apply, residue_eq_zero_iff_norm_lt_one] at this
    have h3 : ‖((yO l₁ : normValuationSubring M) : M)‖ = 1 := hy1'
    linarith
  have hw1 : ‖((w : normValuationSubring M) : M)‖ = 1 := (residue_ne_zero_iff_norm_eq_one w).1 hres
  rw [hsum, norm_mul, hπ, subtype_normValuationSubring_apply, hw1, mul_one]
  exact h0

end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
