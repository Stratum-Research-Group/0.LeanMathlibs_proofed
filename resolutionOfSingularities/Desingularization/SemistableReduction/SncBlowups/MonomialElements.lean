import Desingularization.SemistableReduction.SncBlowups.PreparedCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ := by
  refine ⟨ha.2.2, inv_ne_zero ha.2.1, ?_⟩
  rw [inv_inv]
  exact ha.1

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℤ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow ha n
  | negSucc n =>
    rw [zpow_negSucc]
    exact isUnitIn_inv (isUnitIn_pow ha _)

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {S : Subalgebra k K'} (h : R.map i ≤ S) {a : K}
    (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn S (i a) := by
  refine ⟨h ⟨a, ha.1, rfl⟩, (map_ne_zero i).2 ha.2.1, ?_⟩
  rw [← map_inv₀]
  exact h ⟨_, ha.2.2, rfl⟩

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)

theorem isMonomial_of_isUnitIn {e : K} (he : Desingularization.LogRegularModels.IsUnitIn C.R e) : C.IsMonomial e := ⟨0, by simpa using he⟩

theorem isMonomial_unit_mul {e f : K} (he : Desingularization.LogRegularModels.IsUnitIn C.R e) (hf : C.IsMonomial f) : C.IsMonomial (e * f) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, ?_⟩
  rw [mul_div_assoc]
  exact isUnitIn_mul he ha

theorem prod_monomialCoord_zpow_ne_zero (a : Fin C.r → ℤ) : ∏ i, C.x i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)

theorem isMonomial_monomialCoord (l : Fin C.r) : C.IsMonomial (C.x l) := by
  classical
  refine ⟨Pi.single l 1, ?_⟩
  have hp : ∏ i, C.x i ^ (Pi.single l (1:ℤ) : Fin C.r → ℤ) i = C.x l := by
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hp, div_self (C.x_ne l)]
  exact isUnitIn_one _

theorem ne_zero_of_isMonomial {f : K} (hf : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨a, ha⟩ := hf
  intro h
  apply ha.2.1
  rw [h, zero_div]
end

variable (hR : RegularChartLogCoordCorrespondence k)
include hR
section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)

theorem isMonomial_mul {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) :=
  ((hR.mon C).2.2.2.1 f g hf hg).1

theorem isMonomial_inv {f : K} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ :=
  ((hR.mon C).2.2.2.1 f f hf hf).2.1

theorem isMonomial_div {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f / g) := by
  rw [div_eq_mul_inv]
  exact isMonomial_mul hR C hf (isMonomial_inv hR C hg)

theorem isMonomial_pow {f : K} (hf : C.IsMonomial f) (n : ℕ) : C.IsMonomial (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | succ n ih =>
    rw [pow_succ]
    exact isMonomial_mul hR C ih hf

theorem isMonomial_zpow {f : K} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isMonomial_pow hR C hf n
  | negSucc n =>
    rw [zpow_negSucc]
    exact isMonomial_inv hR C (isMonomial_pow hR C hf _)

theorem isMonomial_prod_zpow {ι : Type} (s : Finset ι) (y : ι → K) (a : ι → ℤ) (h : ∀ l ∈ s, C.IsMonomial (y l)) :
    C.IsMonomial (∏ l ∈ s, y l ^ a l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact isMonomial_mul hR C (isMonomial_zpow hR C (h b (Finset.mem_insert_self b s)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
end

theorem isMonomial_map {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η) (C' : LogCoordinateSystem η') (φ : K →ₐ[k] K')
    (hx : ∀ l, C'.IsMonomial (φ (C.x l))) (hu : ∀ e, Desingularization.LogRegularModels.IsUnitIn C.R e → Desingularization.LogRegularModels.IsUnitIn C'.R (φ e)) {f : K} (hf : C.IsMonomial f) :
    C'.IsMonomial (φ f) := by
  obtain ⟨a, ha⟩ := hf
  have hf' : f = (f / ∏ i, C.x i ^ a i) * ∏ i, C.x i ^ a i :=
    (div_mul_cancel₀ _ (prod_monomialCoord_zpow_ne_zero C a)).symm
  rw [hf', map_mul, map_prod]
  simp_rw [map_zpow₀]
  exact isMonomial_unit_mul C' (hu _ ha) (isMonomial_prod_zpow hR C' _ _ _ fun l _ => hx l)
end Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
