import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem subalgebraSpectrum_properties : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
theorem grading_properties : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k subalgebraSpectrum_properties
theorem variety_properties : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k subalgebraSpectrum_properties grading_properties

theorem parameter_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  obtain ⟨e, z, ht, -, -, -⟩ := F
  show z ≠ 0
  rintro rfl
  exact ht isAlgebraic_zero

theorem homogenizedGenerator_mem_homogenizedIdeal {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ} {R : Subalgebra k L}
    {R0 : Subalgebra k K} (hR0 : R0 ∈ Y) (ho : LiesOver F.embedding R R0) {c : ℕ} (hc : c ≤ n) {g : K} (hg : g ∈ E c R0) :
    F.embedding g * F.gradingElement ^ c ∈ extendedIdeal F.embedding F.gradingElement Y E n R := by
  apply Submodule.subset_span
  refine ⟨c, hc, R0, hR0, ho, g, hg, ?_⟩
  rw [one_mul, zpow_natCast]

theorem mem_span_singleton_iff_exists {R : Subalgebra k L} {x y : L} : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  show x ∈ (Submodule.span R {y} : Set L) ↔ _
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem idealsAtZero_le {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k K} (hR : R ∈ Y) :
    ∀ {a b : ℕ}, a ≤ b → J0 a R ⊆ J0 b R := by
  intro a b hab
  induction hab with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (hH.monomial_at_zero _ R hR)

theorem idealsAtInfinity_le {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k K} (hR : R ∈ Y) :
    ∀ {a b : ℕ}, a ≤ b → Jinf a R ⊆ Jinf b R := by
  intro a b hab
  induction hab with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (hH.monomial_at_infinity _ R hR)

theorem parameter_inv_mem_of_top_weight {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L} (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k L}
    (hn : a₀ + b₀ + 1 ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R) : F.gradingElement⁻¹ ∈ R := by
  obtain ⟨-, R0, hR0, ho, g, hg, hg0, heq⟩ := hn
  have hgE : g ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a₀ + b₀) R0 := by
    obtain ⟨hg1, hg2⟩ := hg
    refine ⟨?_, ?_⟩
    · rw [hH.generates_at_zero (a₀ + b₀) (by omega) R0 hR0]
      rw [hH.generates_at_zero (a₀ + b₀ + 1) (by omega) R0 hR0] at hg1
      exact hg1
    · have h1 : a₀ + b₀ + 1 - (a₀ + b₀) = 0 + 1 := by omega
      have h0 : a₀ + b₀ + 1 - (a₀ + b₀ + 1) = 0 := by omega
      rw [h1]
      rw [h0] at hg2
      exact hH.monomial_at_infinity 0 R0 hR0 hg2
  have hmem := homogenizedGenerator_mem_homogenizedIdeal hR0 ho (n := a₀ + b₀ + 1) (c := a₀ + b₀) (by omega) hgE
  rw [heq, mem_span_singleton_iff_exists] at hmem
  obtain ⟨r, hr, hrEq⟩ := hmem
  have hz : F.gradingElement ≠ 0 := parameter_ne_zero F
  have hig : F.embedding g ≠ 0 := (map_ne_zero_iff _ F.embedding.toRingHom.injective).mpr hg0
  have hprod : F.embedding g * F.gradingElement ^ (a₀ + b₀) * (r * F.gradingElement - 1) = 0 := by
    linear_combination -hrEq
  have hne : F.embedding g * F.gradingElement ^ (a₀ + b₀) ≠ 0 := mul_ne_zero hig (pow_ne_zero _ hz)
  have hrz : r * F.gradingElement = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  rw [← eq_inv_of_mul_eq_one_left hrz]
  exact hr

theorem one_mem_boundary_of_mem_top_slice {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L} (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) :
    ∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (a₀ + b₀ + 1 - 1 / 2), (1 : L) ∈ D R := by
  intro R hR
  obtain ⟨hB, a₁, -, a₂, ha₂, -, h2⟩ := hR
  have hle : a₂ ≤ a₀ + b₀ + 1 := ha₂.1
  have hge : a₀ + b₀ + 1 ≤ a₂ := by
    by_contra hlt
    have h' : a₂ ≤ a₀ + b₀ := by omega
    have h'' : (a₂ : ℚ) ≤ (a₀ : ℚ) + b₀ := by exact_mod_cast h'
    linarith
  have heq : a₂ = a₀ + b₀ + 1 := le_antisymm hle hge
  rw [heq] at ha₂
  have hinv := parameter_inv_mem_of_top_weight hH ha₂
  exact (hH.bad_locus R hB).mpr (Or.inl hinv)

end Desingularization.WeakFactorization.CobordismEnds
