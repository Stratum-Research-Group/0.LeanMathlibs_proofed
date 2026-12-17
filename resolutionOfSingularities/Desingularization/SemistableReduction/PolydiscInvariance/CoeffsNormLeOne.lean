import Desingularization.SemistableReduction.PolydiscInvariance.FlattenCoefficientsBounded
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ τ' : Type}

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤)

include hR in
theorem mem_ring (x : K) : x ∈ η.R := by rw [hR]; trivial

include hR in
theorem toFun_mul (x y : K) : η.v (x * y) = η.v x * η.v y := η.mul x (mem_ring hR x) y (mem_ring hR y)

include hR in
theorem toFun_add_le {x y : K} {t : ℝ} (hx : η.v x ≤ t) (hy : η.v y ≤ t) : η.v (x + y) ≤ t :=
  (η.add x (mem_ring hR x) y (mem_ring hR y)).trans (max_le hx hy)

include hR in
theorem toFun_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, η.v (f i) ≤ t) :
    η.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, GaussNormIsometries.toFun_zero]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact toFun_add_le hR (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def CoeffsNormLeOne (η : Desingularization.LogRegularModels.SeminormPoint k K) (G : MvPowerSeries τ' K) : Prop := ∀ e, η.v (coeff e G) ≤ 1

include hR in
theorem coeffsNormLeOne_mul {G H : MvPowerSeries τ' K} (hG : CoeffsNormLeOne η G) (hH : CoeffsNormLeOne η H) : CoeffsNormLeOne η (G * H) := by
  intro e
  classical
  rw [coeff_mul]
  refine toFun_sum_le hR _ _ zero_le_one fun p _ => ?_
  rw [toFun_mul hR]
  exact mul_le_one₀ (hG _) (η.nonneg _) (hH _)

theorem coeffsNormLeOne_one : CoeffsNormLeOne η (1 : MvPowerSeries τ' K) := by
  classical
  intro e; rw [coeff_one]; split_ifs
  · rw [η.one]
  · rw [GaussNormIsometries.toFun_zero]; exact zero_le_one

theorem coeffsNormLeOne_zero : CoeffsNormLeOne η (0 : MvPowerSeries τ' K) := by
  intro e; rw [map_zero, GaussNormIsometries.toFun_zero]; exact zero_le_one

theorem coeffsNormLeOne_X (i : τ') : CoeffsNormLeOne η (X i : MvPowerSeries τ' K) := by
  classical
  intro e; rw [coeff_X]; split_ifs
  · rw [η.one]
  · rw [GaussNormIsometries.toFun_zero]; exact zero_le_one

theorem coeffsNormLeOne_C {x : K} (hx : η.v x ≤ 1) : CoeffsNormLeOne η (C x : MvPowerSeries τ' K) := by
  classical
  intro e; rw [coeff_C]; split_ifs
  · exact hx
  · rw [GaussNormIsometries.toFun_zero]; exact zero_le_one

include hR in
theorem coeffsNormLeOne_add {G H : MvPowerSeries τ' K} (hG : CoeffsNormLeOne η G) (hH : CoeffsNormLeOne η H) : CoeffsNormLeOne η (G + H) := by
  intro e; rw [map_add]; exact toFun_add_le hR (hG e) (hH e)

include hR in
theorem coeffsNormLeOne_pow {G : MvPowerSeries τ' K} (hG : CoeffsNormLeOne η G) (n : ℕ) : CoeffsNormLeOne η (G ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffsNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffsNormLeOne_mul hR ih hG

include hR in
theorem coeffsNormLeOne_finsuppProd {a : σ → MvPowerSeries τ' K} (ha : ∀ s, CoeffsNormLeOne η (a s)) (d : σ →₀ ℕ) :
    CoeffsNormLeOne η (d.prod fun s e => (a s) ^ e) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (CoeffsNormLeOne η) (fun G H hG hH => coeffsNormLeOne_mul hR hG hH) coeffsNormLeOne_one
    (fun s _ => coeffsNormLeOne_pow hR (ha s) _)

include hR in
theorem toFun_coeff_subst_le {a : σ → MvPowerSeries τ' K} (ha : HasSubst a) (hU : ∀ s, CoeffsNormLeOne η (a s))
    {F : MvPowerSeries σ K} {t : ℝ} (ht : 0 ≤ t) (hF : ∀ d, η.v (coeff d F) ≤ t) (e : τ' →₀ ℕ) :
    η.v (coeff e (subst a F)) ≤ t := by
  rw [coeff_subst ha F e]
  have hfin : (Function.support _).Finite := coeff_subst_finite ha F e
  rw [finsum_eq_sum _ hfin]
  refine toFun_sum_le hR _ _ ht fun d _ => ?_
  rw [smul_eq_mul, toFun_mul hR]
  calc η.v (coeff d F) * η.v (coeff e (d.prod fun s e => (a s) ^ e)) ≤ t * 1 :=
        mul_le_mul (hF d) (coeffsNormLeOne_finsuppProd hR hU d e) (η.nonneg _) ht
    _ = t := mul_one t
end

end Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
