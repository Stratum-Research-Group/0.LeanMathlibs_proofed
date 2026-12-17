import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffsInAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem seminormPoint_ext {w₁ w₂ : SeminormPoint vk K} (hR : w₁.R = w₂.R) (hv : w₁.v = w₂.v) : w₁ = w₂ := by
  cases w₁; cases w₂; cases hR; cases hv; rfl

section
variable {ι : Type} (c : ι → ℝ)

theorem radiusPow_nonneg (hc : ∀ a, 0 ≤ c a) (d : ι →₀ ℕ) : 0 ≤ radiusPow c d := by
  unfold radiusPow Finsupp.prod; exact Finset.prod_nonneg fun a _ => pow_nonneg (hc a) _

theorem radiusPow_zero : radiusPow c 0 = 1 := by unfold radiusPow; exact Finsupp.prod_zero_index

theorem radiusPow_single (a : ι) (n : ℕ) : radiusPow c (Finsupp.single a n) = c a ^ n := by
  unfold radiusPow; exact Finsupp.prod_single_index (pow_zero _)

theorem radiusPow_add (d e : ι →₀ ℕ) : radiusPow c (d + e) = radiusPow c d * radiusPow c e := by
  unfold radiusPow; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

variable (w : SeminormPoint vk K)

noncomputable def gaussNorm (P : MvPolynomial ι K) : ℝ := P.support.fold max 0 fun d => w.v (P.coeff d) * radiusPow c d

theorem coeff_eq_zero_of_not_mem_support {P : MvPolynomial ι K} {d : ι →₀ ℕ} (hd : d ∉ P.support) : P.coeff d = 0 := by
  by_contra h; exact hd (MvPolynomial.mem_support_iff.mpr h)

theorem gaussNorm_le_iff (P : MvPolynomial ι K) {t : ℝ} : gaussNorm c w P ≤ t ↔ 0 ≤ t ∧ ∀ d, w.v (P.coeff d) * radiusPow c d ≤ t := by
  unfold gaussNorm; rw [Finset.fold_max_le]
  refine and_congr_right fun ht => ⟨fun h d => ?_, fun h d _ => h d⟩
  by_cases hd : d ∈ P.support
  · exact h d hd
  · rw [coeff_eq_zero_of_not_mem_support hd, toFun_zero, zero_mul]; exact ht

theorem gaussNorm_nonneg (P : MvPolynomial ι K) : 0 ≤ gaussNorm c w P := by
  unfold gaussNorm; rw [Finset.le_fold_max]; exact Or.inl le_rfl

theorem le_gaussNorm (P : MvPolynomial ι K) (d : ι →₀ ℕ) : w.v (P.coeff d) * radiusPow c d ≤ gaussNorm c w P :=
  ((gaussNorm_le_iff c w P).1 le_rfl).2 d

theorem exists_gaussNorm_eq (hc : ∀ a, 0 ≤ c a) (P : MvPolynomial ι K) : ∃ d, gaussNorm c w P = w.v (P.coeff d) * radiusPow c d := by
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image P.support (fun d => w.v (P.coeff d) * radiusPow c d) hP
    refine ⟨d, le_antisymm ((gaussNorm_le_iff c w P).2 ⟨mul_nonneg (w.nonneg _) (radiusPow_nonneg c hc d), fun e => ?_⟩)
      (le_gaussNorm c w P d)⟩
    by_cases he : e ∈ P.support
    · exact hmax e he
    · rw [coeff_eq_zero_of_not_mem_support he, toFun_zero, zero_mul]; exact mul_nonneg (w.nonneg _) (radiusPow_nonneg c hc d)
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    refine ⟨0, ?_⟩
    have h0 : (0 : ι →₀ ℕ) ∉ P.support := by rw [hP]; exact Finset.notMem_empty _
    rw [coeff_eq_zero_of_not_mem_support h0, toFun_zero, zero_mul]; unfold gaussNorm; rw [hP]; rfl

theorem isBoundedOnPolydisc_coe_iff (P : MvPolynomial ι K) (t : ℝ) :
    IsBoundedOnPolydisc w c (P : MvPowerSeries ι K) t ↔ CoeffsIn w.R P ∧ ∀ d, w.v (P.coeff d) * radiusPow c d ≤ t := by
  simp only [IsBoundedOnPolydisc, HasCoeffsIn, CoeffsIn, MvPolynomial.coeff_coe, SetLike.mem_coe]

theorem gaussNorm_mul (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite ι] (hc : ∀ a, 0 ≤ c a) {P Q : MvPolynomial ι K} (hP : CoeffsIn w.R P)
    (hQ : CoeffsIn w.R Q) : gaussNorm c w (P * Q) = gaussNorm c w P * gaussNorm c w Q := by
  have bP : IsBoundedOnPolydisc w c (P : MvPowerSeries ι K) (gaussNorm c w P) := (isBoundedOnPolydisc_coe_iff c w P _).2 ⟨hP, le_gaussNorm c w P⟩
  have bQ : IsBoundedOnPolydisc w c (Q : MvPowerSeries ι K) (gaussNorm c w Q) := (isBoundedOnPolydisc_coe_iff c w Q _).2 ⟨hQ, le_gaussNorm c w Q⟩
  apply le_antisymm
  · have := hWeightedBoundProperties.mul hc bP bQ
    rw [← MvPolynomial.coe_mul, isBoundedOnPolydisc_coe_iff] at this
    exact (gaussNorm_le_iff c w _).2 ⟨mul_nonneg (gaussNorm_nonneg c w P) (gaussNorm_nonneg c w Q), this.2⟩
  · have bPQ : IsBoundedOnPolydisc w c ((P : MvPowerSeries ι K) * Q) (gaussNorm c w (P * Q)) := by
      rw [← MvPolynomial.coe_mul, isBoundedOnPolydisc_coe_iff]; exact ⟨coeffsIn_mul hP hQ, le_gaussNorm c w _⟩
    obtain ⟨d, hd⟩ := exists_gaussNorm_eq c w hc P
    obtain ⟨e, he⟩ := exists_gaussNorm_eq c w hc Q
    have := hWeightedBoundProperties.cancel hc bP bQ bPQ d e
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe] at this
    rw [hd, he]; exact this

theorem gaussNorm_add_le (hc : ∀ a, 0 ≤ c a) {P Q : MvPolynomial ι K} (hP : CoeffsIn w.R P) (hQ : CoeffsIn w.R Q) :
    gaussNorm c w (P + Q) ≤ max (gaussNorm c w P) (gaussNorm c w Q) := by
  refine (gaussNorm_le_iff c w _).2 ⟨le_max_of_le_left (gaussNorm_nonneg c w P), fun d => ?_⟩
  rw [MvPolynomial.coeff_add_apply]
  calc w.v (P.coeff d + Q.coeff d) * radiusPow c d ≤ max (w.v (P.coeff d)) (w.v (Q.coeff d)) * radiusPow c d :=
        mul_le_mul_of_nonneg_right (w.add _ (hP d) _ (hQ d)) (radiusPow_nonneg c hc d)
    _ = max (w.v (P.coeff d) * radiusPow c d) (w.v (Q.coeff d) * radiusPow c d) := max_mul_of_nonneg _ _ (radiusPow_nonneg c hc d)
    _ ≤ max (gaussNorm c w P) (gaussNorm c w Q) := max_le_max (le_gaussNorm c w P d) (le_gaussNorm c w Q d)

theorem gaussNorm_C (f : K) : gaussNorm c w (MvPolynomial.C f : MvPolynomial ι K) = w.v f := by
  classical
  apply le_antisymm
  · refine (gaussNorm_le_iff c w _).2 ⟨w.nonneg f, fun d => ?_⟩
    rw [MvPolynomial.coeff_C]; split_ifs with h
    · subst h; rw [radiusPow_zero, mul_one]
    · rw [toFun_zero, zero_mul]; exact w.nonneg f
  · have := le_gaussNorm c w (MvPolynomial.C f : MvPolynomial ι K) 0
    rwa [MvPolynomial.coeff_C, if_pos rfl, radiusPow_zero, mul_one] at this

theorem gaussNorm_one : gaussNorm c w (1 : MvPolynomial ι K) = 1 := by
  have := gaussNorm_C c w (1 : K) (ι := ι); rwa [map_one, w.one] at this

theorem gaussNorm_X (hc : ∀ a, 0 ≤ c a) (a : ι) : gaussNorm c w (MvPolynomial.X a : MvPolynomial ι K) = c a := by
  classical
  apply le_antisymm
  · refine (gaussNorm_le_iff c w _).2 ⟨hc a, fun d => ?_⟩
    rw [MvPolynomial.coeff_X']; split_ifs with h
    · subst h; rw [radiusPow_single, w.one, pow_one, one_mul]
    · rw [toFun_zero, zero_mul]; exact hc a
  · have := le_gaussNorm c w (MvPolynomial.X a : MvPolynomial ι K) (Finsupp.single a 1)
    rw [MvPolynomial.coeff_X', if_pos rfl, w.one, one_mul, radiusPow_single, pow_one] at this; exact this

end

section
variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}

theorem toFun_eval₂_eq_gaussNorm_of_isGaussExtension (hG : IsGaussExtension i v c η η') {P : MvPolynomial ι K} (hP : CoeffsIn η.R P) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ η'.R ∧
      η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) = gaussNorm c η P := by
  obtain ⟨⟨hR, hv⟩, hL, hc, hlow⟩ := hG
  have hmem : MvPolynomial.eval₂ (i : K →+* K') v P ∈ η'.R := hL.1 (eval₂_mem_adjoin_of_coeffsIn i v hP)
  refine ⟨hmem, le_antisymm ?_ ((gaussNorm_le_iff c η P).2 ⟨η'.nonneg _, hlow P hP⟩)⟩
  have hva : ∀ a, v a ∈ η'.R := fun a => hL.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  rw [MvPolynomial.eval₂_eq]
  refine (sum_mem_support_and_toFun_sum_le η' _ _ (gaussNorm_nonneg c η P) fun d _ => ?_).2
  have hpr := prod_mem_support_and_toFun_prod η' d.support (fun a => v a ^ d a) (fun a _ => η'.R.pow_mem (hva a) _)
  have hi : (i : K →+* K') (P.coeff d) ∈ η'.R := by
    have := hP d; rw [hR] at this; exact this
  have hvi : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hv _).symm
  refine ⟨η'.R.mul_mem hi hpr.1, ?_⟩
  rw [η'.mul _ hi _ hpr.1, hpr.2, hvi]
  refine le_trans (le_of_eq ?_) (le_gaussNorm c η P d)
  congr 1
  unfold radiusPow Finsupp.prod
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [toFun_pow η' (hva a), hc]

theorem exists_coeffsIn_toFun_eq_gaussNorm_of_isGaussExtension (hG : IsGaussExtension i v c η η') {x : K'}
    (hx : x ∈ Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, CoeffsIn η.R P ∧ MvPolynomial.eval₂ (i : K →+* K') v P = x ∧ x ∈ η'.R ∧ η'.v x = gaussNorm c η P := by
  obtain ⟨P, hP, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hx
  exact ⟨P, hP, rfl, toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hP⟩

theorem eq_of_isGaussExtension {η₁ η₂ : SeminormPoint vk K'} (h₁ : IsGaussExtension i v c η η₁) (h₂ : IsGaussExtension i v c η η₂) : η₁ = η₂ := by
  have hA : ∀ x ∈ Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v), η₁.v x = η₂.v x := by
    intro x hx
    obtain ⟨P, hP, rfl, -, e1⟩ := exists_coeffsIn_toFun_eq_gaussNorm_of_isGaussExtension h₁ hx
    rw [e1, (toFun_eval₂_eq_gaussNorm_of_isGaussExtension h₂ hP).2]
  have sub : ∀ {w₁ w₂ : SeminormPoint vk K'}, IsGaussExtension i v c η w₁ → IsGaussExtension i v c η w₂ →
      (∀ x ∈ Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v), w₁.v x = w₂.v x) →
      ∀ x ∈ w₁.R, x ∈ w₂.R ∧ w₁.v x = w₂.v x := by
    intro w₁ w₂ g₁ g₂ hA x hx
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := g₁.2.1.2 x hx
    have hb2 : IsUnitIn w₂.R b := isUnitIn_of_toFun_ne_zero w₂ (g₂.2.1.1 hb) (by rw [← hA b hb]; exact toFun_ne_zero_of_isUnitIn w₁ hu)
    have ha2 := g₂.2.1.1 ha
    refine ⟨by rw [div_eq_mul_inv]; exact w₂.R.mul_mem ha2 hb2.2.2, ?_⟩
    have e1 : w₁.v (a / b) * w₁.v b = w₁.v a := by
      rw [← w₁.mul _ hx _ hu.1, div_mul_cancel₀ a hu.2.1]
    have e2 : w₂.v (a / b) * w₂.v b = w₂.v a := by
      rw [← w₂.mul _ (by rw [div_eq_mul_inv]; exact w₂.R.mul_mem ha2 hb2.2.2) _ hb2.1, div_mul_cancel₀ a hu.2.1]
    have hbne : w₁.v b ≠ 0 := toFun_ne_zero_of_isUnitIn w₁ hu
    rw [← hA b hb, ← hA a ha] at e2
    exact mul_right_cancel₀ hbne (e1.trans e2.symm)
  have s12 := sub h₁ h₂ hA
  have s21 := sub h₂ h₁ (fun x hx => (hA x hx).symm)
  have hR : η₁.R = η₂.R := Subalgebra.ext fun x => ⟨fun h => (s12 x h).1, fun h => (s21 x h).1⟩
  refine seminormPoint_ext hR (funext fun x => ?_)
  by_cases hx : x ∈ η₁.R
  · exact (s12 x hx).2
  · rw [η₁.junk x hx, η₂.junk x (by rw [← hR]; exact hx)]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
