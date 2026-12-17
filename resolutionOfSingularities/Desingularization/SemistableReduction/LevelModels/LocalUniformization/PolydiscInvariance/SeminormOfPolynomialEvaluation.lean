import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EtaleBallInvarianceGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallMoveRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem sum_mem_support_and_le (w : SeminormPoint vk K') {ι : Type} (S : Finset ι) (f : ι → K') {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ S, f j ∈ w.R ∧ w.v (f j) ≤ t) : (∑ j ∈ S, f j) ∈ w.R ∧ w.v (∑ j ∈ S, f j) ≤ t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨w.R.add_mem h1.1 h2.1, le_trans (w.add _ h1.1 _ h2.1) (max_le h1.2 h2.2)⟩

theorem toFun_prod (w : SeminormPoint vk K') {ι : Type} (S : Finset ι) (g : ι → K') (h : ∀ j ∈ S, g j ∈ w.R) :
    (∏ j ∈ S, g j) ∈ w.R ∧ w.v (∏ j ∈ S, g j) = ∏ j ∈ S, w.v (g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨w.R.one_mem, w.one⟩
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨w.R.mul_mem h1 h2.1, by rw [w.mul _ h1 _ h2.1, h2.2]⟩

theorem toFun_monomial_eq_radiusPow {s : ℕ} (w : SeminormPoint vk K') (v : Fin s → K') (c : Fin s → ℝ) (hv : ∀ a, v a ∈ w.R ∧ w.v (v a) = c a)
    (m : Fin s →₀ ℕ) : (m.prod fun j n => v j ^ n) ∈ w.R ∧ w.v (m.prod fun j n => v j ^ n) = radiusPow c m := by
  have := toFun_prod w m.support (fun j => v j ^ m j) (fun j _ => w.R.pow_mem (hv j).1 _)
  refine ⟨this.1, ?_⟩
  unfold Finsupp.prod radiusPow
  rw [this.2]
  exact Finset.prod_congr rfl fun j _ => by rw [toFun_pow w (hv j).1, (hv j).2]

theorem eval₂_mem_support_and_le {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (w0 : SeminormPoint vk K) (w : SeminormPoint vk K')
    (hR : IsRestriction i w w0) (hv : ∀ a, v a ∈ w.R ∧ w.v (v a) = c a) (P : MvPolynomial (Fin s) K)
    (hP : ∀ m, P.coeff m ∈ w0.R) {t : ℝ} (ht : 0 ≤ t) (h : ∀ m, w0.v (P.coeff m) * radiusPow c m ≤ t) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ w.R ∧ w.v (MvPolynomial.eval₂ (i : K →+* K') v P) ≤ t := by
  rw [MvPolynomial.eval₂_eq]
  refine sum_mem_support_and_le w _ _ ht fun m _ => ?_
  have hi : i (P.coeff m) ∈ w.R := by
    have := hP m; rw [hR.1] at this; exact this
  have hm := toFun_monomial_eq_radiusPow w v c hv m
  have e : (∏ j ∈ m.support, v j ^ m j) = m.prod fun j n => v j ^ n := rfl
  refine ⟨w.R.mul_mem hi (e ▸ hm.1), ?_⟩
  show w.v ((i : K →+* K') (P.coeff m) * ∏ j ∈ m.support, v j ^ m j) ≤ t
  rw [e, show ((i : K →+* K') (P.coeff m)) = i (P.coeff m) from rfl, w.mul _ hi _ hm.1, hm.2]
  have := hR.2 (P.coeff m)
  show w.v (i (P.coeff m)) * radiusPow c m ≤ t
  rw [← this]; exact h m

theorem exists_mvPolynomial_of_mem_adjoin {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (R : Subalgebra vk.integer K) :
    ∀ y ∈ Algebra.adjoin vk.integer (i '' (R : Set K) ∪ Set.range v), ∃ P : MvPolynomial (Fin s) K,
      (∀ m, P.coeff m ∈ R) ∧ y = MvPolynomial.eval₂ (i : K →+* K') v P := by
  classical
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C g, fun m => ?_, by simp⟩
      rw [MvPolynomial.coeff_C]; split_ifs
      · exact hg
      · exact R.zero_mem
    · refine ⟨MvPolynomial.X a, fun m => ?_, by simp⟩
      rw [MvPolynomial.coeff_X']; split_ifs
      · exact R.one_mem
      · exact R.zero_mem
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap vk.integer K r), fun m => ?_, by simp⟩
    rw [MvPolynomial.coeff_C]; split_ifs
    · exact R.algebraMap_mem r
    · exact R.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun m => by rw [MvPolynomial.coeff_add_apply]; exact R.add_mem (hP m) (hQ m), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun m => ?_, by simp⟩
    rw [MvPolynomial.coeff_mul]
    exact Subalgebra.sum_mem _ fun p _ => R.mul_mem (hP _) (hQ _)

theorem exists_mul_mem_adjoin_of_isFractionSubalgebra {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (R S : Subalgebra vk.integer K) (hfr : IsFractionSubalgebra R) :
    ∀ y ∈ Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v), ∃ B ∈ R, B ≠ 0 ∧
      i B * y ∈ Algebra.adjoin vk.integer (i '' (R : Set K) ∪ Set.range v) := by
  intro y hy
  set A := Algebra.adjoin vk.integer (i '' (R : Set K) ∪ Set.range v)
  have hiR : ∀ g ∈ R, i g ∈ A := fun g hg => Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩)
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, -, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr g
      refine ⟨b, hb, hb0, ?_⟩
      rw [← map_mul, mul_div_cancel₀ _ hb0]; exact hiR a ha
    · exact ⟨1, R.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)⟩
  | algebraMap r => exact ⟨1, R.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact A.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨B, hB, hB0, hBx⟩ := hx
    obtain ⟨B', hB', hB0', hBy⟩ := hy
    refine ⟨B * B', R.mul_mem hB hB', mul_ne_zero hB0 hB0', ?_⟩
    have e : i (B * B') * (x + y) = i B' * (i B * x) + i B * (i B' * y) := by rw [map_mul]; ring
    rw [e]; exact A.add_mem (A.mul_mem (hiR _ hB') hBx) (A.mul_mem (hiR _ hB) hBy)
  | mul x y _ _ hx hy =>
    obtain ⟨B, hB, hB0, hBx⟩ := hx
    obtain ⟨B', hB', hB0', hBy⟩ := hy
    refine ⟨B * B', R.mul_mem hB hB', mul_ne_zero hB0 hB0', ?_⟩
    have e : i (B * B') * (x * y) = (i B * x) * (i B' * y) := by rw [map_mul]; ring
    rw [e]; exact A.mul_mem hBx hBy

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
