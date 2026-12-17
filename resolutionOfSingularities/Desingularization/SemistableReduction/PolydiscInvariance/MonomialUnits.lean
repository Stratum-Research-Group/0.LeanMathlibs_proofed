import Desingularization.SemistableReduction.PolydiscInvariance.Directions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall.MonomialLocalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)

theorem isMonomial_of_isUnitIn {e : K} (he : Desingularization.LogRegularModels.IsUnitIn C.R e) : C.IsMonomial e := ⟨0, by simpa using he⟩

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
  | zero => rw [pow_zero]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | succ n ih => rw [pow_succ]; exact isMonomial_mul hR C ih hf

theorem isMonomial_zpow {f : K} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isMonomial_pow hR C hf n
  | negSucc n => rw [zpow_negSucc]; exact isMonomial_inv hR C (isMonomial_pow hR C hf _)

theorem isMonomial_prod_zpow {ι : Type} (s : Finset ι) (y : ι → K) (a : ι → ℤ) (h : ∀ l ∈ s, C.IsMonomial (y l)) :
    C.IsMonomial (∏ l ∈ s, y l ^ a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact isMonomial_mul hR C (isMonomial_zpow hR C (h b (Finset.mem_insert_self b s)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
end
end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall.MonomialLocalization
