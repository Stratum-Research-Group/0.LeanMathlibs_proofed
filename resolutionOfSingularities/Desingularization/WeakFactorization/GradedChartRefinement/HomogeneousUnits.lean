import Desingularization.WeakFactorization.CobordismIdeals.ConditionsWithBoundary
import Desingularization.WeakFactorization.InvariantCharts.QuotientCharts
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.GradedChartRefinement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnitIn_mul {R : Subalgebra k E} {x y : E} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  obtain ⟨hxR, hx0, hxi⟩ := hx
  obtain ⟨hyR, hy0, hyi⟩ := hy
  refine ⟨R.mul_mem hxR hyR, mul_ne_zero hx0 hy0, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hxi hyi

theorem isUnitIn_pow {R : Subalgebra k E} {x : E} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (m : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ m) := by
  refine ⟨R.pow_mem hx.1 m, pow_ne_zero m hx.2.1, ?_⟩
  rw [← inv_pow]
  exact R.pow_mem hx.2.2 m

theorem isUnitIn_inv {R : Subalgebra k E} {x : E} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn R x⁻¹ := by
  refine ⟨h.2.2, inv_ne_zero h.2.1, ?_⟩
  rw [inv_inv]
  exact h.1

theorem isUnitIn_left_of_mul {R : Subalgebra k E} {x y : E} (hx : x ∈ R) (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, hxy0, hxyi⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact R.mul_mem hy hxyi

theorem isUnitIn_right_of_mul {R : Subalgebra k E} {x y : E} (hx : x ∈ R) (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R y := by
  rw [mul_comm] at h
  exact isUnitIn_left_of_mul hy hx h

theorem isUnitIn_of_mem_of_inv_mem {A R : Subalgebra k E} (hAR : A ≤ R) {x : E} (hx : x ∈ A) (hx0 : x ≠ 0) (hxi : x⁻¹ ∈ A) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  exact ⟨hAR hx, hx0, hAR hxi⟩

private theorem isUnitIn_zpow {R : Subalgebra k E} {x : E} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℤ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow hx n
  | negSucc n =>
    rw [zpow_negSucc]
    exact isUnitIn_inv (isUnitIn_pow hx (n + 1))

theorem exists_isUnitIn_of_sum (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra k E} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {ι : Type*}
    (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (∑ i ∈ s, f i)) : ∃ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (f i) := by
  by_contra hne
  push Not at hne
  have hmem : (∑ i ∈ s, f i) ∈ _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.nonUnits R) := by
    show (∑ i ∈ s, f i) ∈ Submodule.span (↥R) (_root_.Desingularization.LogRegularModels.nonUnits R)
    refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ?_
    exact ⟨hf i hi, hne i hi⟩
  rw [hB.nonU_add hR] at hmem
  exact hmem.2 h

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)

private theorem hp_one : (1 : L) ∈ F.homogeneousPart 0 := F.grading.one

private theorem hp_mul {a b : ℤ} {x y : L} (hx : x ∈ F.homogeneousPart a) (hy : y ∈ F.homogeneousPart b) :
    x * y ∈ F.homogeneousPart (a + b) :=
  F.grading.mul _ _ x y hx hy

private theorem hp_of_eq {a b : ℤ} {x : L} (e : a = b) (hx : x ∈ F.homogeneousPart a) : x ∈ F.homogeneousPart b :=
  e ▸ hx

private theorem hp_inv {a : ℤ} {x : L} (hx : x ∈ F.homogeneousPart a) : x⁻¹ ∈ F.homogeneousPart (-a) :=
  F.grading.inv _ x hx

theorem zpow_mem_degree {a : ℤ} {x : L} (hx : x ∈ F.homogeneousPart a) (m : ℤ) : x ^ m ∈ F.homogeneousPart (m * a) := by
  have hnat : ∀ n : ℕ, x ^ n ∈ F.homogeneousPart ((n : ℤ) * a) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact hp_one F
    | succ n ih =>
      rw [pow_succ]
      refine hp_of_eq F ?_ (hp_mul F ih hx)
      push_cast
      ring
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    refine hp_of_eq F ?_ (hp_inv F (hnat (n + 1)))
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem inv_mem_degree {a : ℤ} {x : L} (hx : x ∈ F.homogeneousPart a) : x⁻¹ ∈ F.homogeneousPart (-a) := by
  exact F.grading.inv _ x hx

theorem mem_degree_of_mem_component {l : Fin 1 → ℤ} {x : L} (h : x ∈ F.grading.pc l) : x ∈ F.homogeneousPart (l 0) := by
  have e : l = fun _ => l 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [e] at h
  exact h

theorem exists_homogeneous_units_of_unit (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A R : Subalgebra k L} (hA : F.grading.IsInvariant A)
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) {t : L} {d : ℤ} (ht : t ∈ F.homogeneousPart d) (htu : _root_.Desingularization.LogRegularModels.IsUnitIn R t) :
    ∃ m : ℤ, ∃ y ∈ A, y ∈ F.homogeneousPart m ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R y ∧ ∃ z ∈ A, z ∈ F.homogeneousPart (d + m) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R z := by
  have hS : ∀ f ∈ ({1} : Set L), Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading f := by
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, F.grading.one⟩
  have hspan : t ∈ _root_.Desingularization.LogRegularModels.spanIn R ({1} : Set L) := by
    show t ∈ Submodule.span (↥R) ({1} : Set L)
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨t, htu.1⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  obtain ⟨g, hgA, ⟨l, hgl⟩, hgu, hgt⟩ := hG.denom hA hR hS ⟨fun _ => d, ht⟩ hspan
  have hgtA : g * t ∈ A := by
    change g * t ∈ Submodule.span (↥A) ({1} : Set L) at hgt
    rw [Submodule.mem_span_singleton] at hgt
    obtain ⟨c, hc⟩ := hgt
    rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact c.2
  refine ⟨l 0, g, hgA, mem_degree_of_mem_component F hgl, hgu, g * t, hgtA, ?_, isUnitIn_mul hgu htu⟩
  rw [add_comm]
  exact hp_mul F (mem_degree_of_mem_component F hgl) ht

theorem exists_unit_of_degree_of_units {A R : Subalgebra k L} (hAR : A ≤ R) {h : L} (hh : h ∈ A) (hh0 : h ≠ 0) (hhi : h⁻¹ ∈ A)
    {N : ℕ} (hN : h ∈ F.homogeneousPart ((N : ℤ) + 1)) {m d : ℤ} {y z : L} (hy : y ∈ A) (hyd : y ∈ F.homogeneousPart m)
    (hyu : _root_.Desingularization.LogRegularModels.IsUnitIn R y) (hz : z ∈ A) (hzd : z ∈ F.homogeneousPart (d + m)) (hzu : _root_.Desingularization.LogRegularModels.IsUnitIn R z) :
    ∃ a ∈ A, a ∈ F.homogeneousPart d ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  have hhA : _root_.Desingularization.LogRegularModels.IsUnitIn A h := isUnitIn_of_mem_of_inv_mem le_rfl hh hh0 hhi
  have hhR : _root_.Desingularization.LogRegularModels.IsUnitIn R h := isUnitIn_of_mem_of_inv_mem hAR hh hh0 hhi
  have hpowA : _root_.Desingularization.LogRegularModels.IsUnitIn A (h ^ (-m)) := isUnitIn_zpow hhA (-m)
  have hyN : y ^ N ∈ F.homogeneousPart ((N : ℤ) * m) := by
    have := zpow_mem_degree F hyd (N : ℤ)
    rwa [zpow_natCast] at this
  refine ⟨y ^ N * z * h ^ (-m), A.mul_mem (A.mul_mem (A.pow_mem hy N) hz) hpowA.1, ?_, ?_⟩
  · refine hp_of_eq F ?_ (hp_mul F (hp_mul F hyN hzd) (zpow_mem_degree F hN (-m)))
    ring
  · exact isUnitIn_mul (isUnitIn_mul (isUnitIn_pow hyu N) hzu) (isUnitIn_zpow hhR (-m))

theorem exists_units_of_degree_one_and_neg_one (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A R : Subalgebra k L} (hA : F.grading.IsInvariant A)
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) {h : L} (hh : h ∈ A) (hh0 : h ≠ 0) (hhi : h⁻¹ ∈ A) {n : ℤ} (hn : n ≠ 0)
    (hhn : h ∈ F.homogeneousPart n) {t : L} (ht : t ∈ F.homogeneousPart 1) (htu : _root_.Desingularization.LogRegularModels.IsUnitIn R t) :
    ∃ a ∈ A, a ∈ F.homogeneousPart 1 ∧ ∃ b ∈ A, b ∈ F.homogeneousPart (-1) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  have hAR : A ≤ R := ((hB.spec_iff).mp hR).2.1
  obtain ⟨h', hh', hh'0, hh'i, N, hN⟩ : ∃ h' ∈ A, h' ≠ 0 ∧ h'⁻¹ ∈ A ∧ ∃ N : ℕ, h' ∈ F.homogeneousPart ((N : ℤ) + 1) := by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · refine ⟨h⁻¹, hhi, inv_ne_zero hh0, by rwa [inv_inv], (-n - 1).toNat, ?_⟩
      have e : (((-n - 1).toNat : ℕ) : ℤ) + 1 = -n := by
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      rw [e]
      exact inv_mem_degree F hhn
    · refine ⟨h, hh, hh0, hhi, (n - 1).toNat, ?_⟩
      have e : (((n - 1).toNat : ℕ) : ℤ) + 1 = n := by
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      rw [e]
      exact hhn
  obtain ⟨m, y, hy, hyd, hyu, z, hz, hzd, hzu⟩ := exists_homogeneous_units_of_unit F hB hG hA hR ht htu
  obtain ⟨a, ha, had, hau⟩ := exists_unit_of_degree_of_units F hAR hh' hh'0 hh'i hN hy hyd hyu hz hzd hzu
  have htinv : t⁻¹ ∈ F.homogeneousPart (-1) := inv_mem_degree F ht
  obtain ⟨m', y', hy', hyd', hyu', z', hz', hzd', hzu'⟩ :=
    exists_homogeneous_units_of_unit F hB hG hA hR htinv (isUnitIn_inv htu)
  obtain ⟨b, hb, hbd, hbu⟩ := exists_unit_of_degree_of_units F hAR hh' hh'0 hh'i hN hy' hyd' hyu' hz' hzd' hzu'
  exact ⟨a, ha, had, b, hb, hbd, isUnitIn_mul hau hbu⟩

end

end Desingularization.WeakFactorization.GradedChartRefinement
