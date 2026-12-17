import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PolydiscInvariance.UnitDenominatorSubalgebra
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TorusLaw
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem exists_mvPolynomial_eval₂_of_mem_adjoin (i : K →ₐ[k] K') (v : Fin s → K') (R₀ : Subalgebra k K) {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial (Fin s) K, (∀ d, P.coeff d ∈ R₀) ∧ x = MvPolynomial.eval₂ (i : K →+* K') v P := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C r, fun d => ?_, by rw [MvPolynomial.eval₂_C]; rfl⟩
      rw [MvPolynomial.coeff_C]; split_ifs
      · exact hr
      · exact R₀.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by rw [MvPolynomial.eval₂_X]⟩
      rw [MvPolynomial.coeff_X']; split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap k K r), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]; split_ifs
      · exact R₀.algebraMap_mem r
      · exact R₀.zero_mem
    · rw [MvPolynomial.eval₂_C]; exact (i.commutes r).symm
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add_apply]; exact R₀.add_mem (hP d) (hQ d),
      by rw [MvPolynomial.eval₂_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, fun d => by
      rw [MvPolynomial.coeff_mul]; exact R₀.sum_mem fun p _ => R₀.mul_mem (hP _) (hQ _),
      by rw [MvPolynomial.eval₂_mul]⟩

section
variable {w : Desingularization.LogRegularModels.SeminormPoint k K'} (hw : w.R = ⊤)
include hw

theorem toFun_prod {α : Type*} (t : Finset α) (g : α → K') : w.v (∏ a ∈ t, g a) = ∏ a ∈ t, w.v (g a) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w.one]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul hw, ih]
end

variable {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem toFun_eval₂_le_of_coeff_mul_radiusPow_le (hg : IsGaussExtension i v c η η') (hR' : η'.R = ⊤) (hc0 : ∀ a, 0 ≤ c a)
    (P : MvPolynomial (Fin s) K) (t : ℝ) (ht : 0 ≤ t) (h : ∀ d, η.v (P.coeff d) * radiusPow c d ≤ t) :
    η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) ≤ t := by
  rw [MvPolynomial.eval₂_eq]
  refine toFun_sum_le hR' _ _ t ht fun d _ => ?_
  rw [toFun_mul hR', toFun_prod hR']
  have e1 : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hg.1.2 _).symm
  have e2 : ∏ a ∈ d.support, η'.v (v a ^ d a) = radiusPow c d := by
    unfold radiusPow Finsupp.prod
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [toFun_pow hR', hg.2.2.1]
  rw [e1, e2]; exact h d

theorem radiusPow_nonneg (hc0 : ∀ a, 0 ≤ c a) (d : Fin s →₀ ℕ) : 0 ≤ radiusPow c d :=
  Finset.prod_nonneg fun a _ => pow_nonneg (hc0 a) _

theorem radiusPow_le_one (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∀ a, c a ≤ 1) (d : Fin s →₀ ℕ) : radiusPow c d ≤ 1 :=
  Finset.prod_le_one₀ (fun a _ => pow_nonneg (hc0 a) _) fun a _ => pow_le_one₀ (hc0 a) (hc1 a)

theorem exists_lt_one_forall_le {α : Type*} (t : Finset α) (g : α → ℝ) : ∃ m < 1, 0 ≤ m ∧ ∀ a ∈ t, g a < 1 → g a ≤ m := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, zero_lt_one, le_rfl, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a t _ ih =>
    obtain ⟨m, hm1, hm0, hm⟩ := ih
    by_cases hga : g a < 1
    · refine ⟨max m (g a), max_lt hm1 hga, le_max_of_le_left hm0, fun b hb hgb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact le_max_right _ _
      · exact le_max_of_le_left (hm b hb hgb)
    · refine ⟨m, hm1, hm0, fun b hb hgb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd hgb hga
      · exact hm b hb hgb

theorem radiusPow_le_of_lt_one {c₁ : ℝ} (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∀ a, c a ≤ 1) (hm : ∀ a, c a < 1 → c a ≤ c₁)
    (d : Fin s →₀ ℕ) (h : radiusPow c d < 1) : radiusPow c d ≤ c₁ := by
  classical
  unfold radiusPow Finsupp.prod at h ⊢
  by_contra hne
  have key : ∀ a ∈ d.support, c a = 1 := by
    intro a ha
    by_contra hca
    have hlt : c a < 1 := lt_of_le_of_ne (hc1 a) hca
    apply hne
    rw [← Finset.mul_prod_erase _ _ ha]
    have hp : ∏ x ∈ d.support.erase a, c x ^ d x ≤ 1 :=
      Finset.prod_le_one₀ (fun x _ => pow_nonneg (hc0 x) _) fun x _ => pow_le_one₀ (hc0 x) (hc1 x)
    have hda : d a ≠ 0 := Finsupp.mem_support_iff.1 ha
    calc c a ^ d a * ∏ x ∈ d.support.erase a, c x ^ d x ≤ c a ^ d a * 1 :=
          mul_le_mul_of_nonneg_left hp (pow_nonneg (hc0 a) _)
      _ = c a ^ d a := mul_one _
      _ ≤ c a := pow_le_of_le_one (hc0 a) (hc1 a) hda
      _ ≤ c₁ := hm a hlt
  rw [Finset.prod_congr rfl fun a ha => show c a ^ d a = 1 by rw [key a ha, one_pow],
    Finset.prod_const_one] at h
  exact lt_irrefl _ h

end Desingularization.SemistableReduction.CubeTranslations.TorusLaw
