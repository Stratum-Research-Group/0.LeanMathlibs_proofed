import Desingularization.SemistableReduction.SncBlowups.VariableTorusInduction
import Desingularization.SemistableReduction.SncBlowups.MonomialElements
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)

theorem mon_mul {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, ?_⟩
  have hx : ∏ i, C.x i ^ (a + b) i = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, zpow_add₀ (C.x_ne i)]
  rw [hx, ← div_mul_div_comm]
  exact isUnitIn_mul ha hb

theorem mon_inv {f : K} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨-a, ?_⟩
  have hx : ∏ i, C.x i ^ (-a) i = (∏ i, C.x i ^ a i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  have e : f⁻¹ / (∏ i, C.x i ^ a i)⁻¹ = (f / ∏ i, C.x i ^ a i)⁻¹ := by
    rw [inv_div, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  rw [hx, e]
  exact isUnitIn_inv ha

theorem mon_pow {f : K} (hf : C.IsMonomial f) (n : ℕ) : C.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | succ n ih => rw [pow_succ]; exact mon_mul C ih hf

theorem mon_zpow {f : K} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact mon_pow C hf n
  | negSucc n => rw [zpow_negSucc]; exact mon_inv C (mon_pow C hf _)

theorem mon_prod {ι : Type} (s : Finset ι) (y : ι → K) (a : ι → ℤ) (h : ∀ l ∈ s, C.IsMonomial (y l)) :
    C.IsMonomial (∏ l ∈ s, y l ^ a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact mon_mul C (mon_zpow C (h b (Finset.mem_insert_self b s)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem mon_map {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (C' : LogCoordinateSystem η') (φ : K →ₐ[k] K')
    (hx : ∀ l, C'.IsMonomial (φ (C.x l))) (hu : ∀ e, Desingularization.LogRegularModels.IsUnitIn C.R e → Desingularization.LogRegularModels.IsUnitIn C'.R (φ e)) {f : K} (hf : C.IsMonomial f) :
    C'.IsMonomial (φ f) := by
  obtain ⟨a, ha⟩ := hf
  have hf : f = (f / ∏ i, C.x i ^ a i) * ∏ i, C.x i ^ a i := (div_mul_cancel₀ _ (prod_monomialCoord_zpow_ne_zero C a)).symm
  rw [hf, map_mul, map_prod]
  simp_rw [map_zpow₀]
  exact isMonomial_unit_mul C' (hu _ ha) (mon_prod C' _ _ _ fun l _ => hx l)

end

section
variable {k K' K'' : Type u} [Field k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem map_mem_of_mem_spec_of_center (hB : SubalgebraSpectrumProperties k) {S R : Subalgebra k K'} (hR : R ∈ Desingularization.LogRegularModels.spec S) {w : Desingularization.LogRegularModels.SeminormPoint k K'} (hc : w.HasCenter R)
    (i' : K' →ₐ[k] K'') {w'' : Desingularization.LogRegularModels.SeminormPoint k K''} (hres : ∀ f, w.v f = w''.v (i' f)) {T : Subalgebra k K''}
    (hcT : w''.HasCenter T) (hS : ∀ f ∈ S, i' f ∈ T) : ∀ f ∈ R, i' f ∈ T := by
  intro f hf
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.1 hR
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr f hf
  have hb1 : w''.v (i' b) = 1 := by rw [← hres]; exact valuation_eq_one_of_isUnitIn hc hbu
  have hbT := isUnitIn_of_hasCenter hcT (hS b hb) hb1
  rw [map_div₀, div_eq_mul_inv]
  exact T.mul_mem (hS a ha) hbT.2.2

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
