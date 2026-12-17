import Desingularization.WeakFactorization.QuotientsAsBlowups.BlowupChartPredicates
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isUnitIn_one (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hx hy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  exact ⟨R.mul_mem hx1 hy1, mul_ne_zero hx2 hy2, by rw [mul_inv]; exact R.mul_mem hx3 hy3⟩

private theorem fracForm_add (F : GradedExtension k K L) (A : Subalgebra k L) (R0 : Subalgebra k K)
    {c c' : L} (hc : ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ c = a / F.embedding b) (hc' : ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ c' = a / F.embedding b) : ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ c + c' = a / F.embedding b := by
  obtain ⟨a, ha, b, hb, hub, rfl⟩ := hc
  obtain ⟨a', ha', b', hb', hub', rfl⟩ := hc'
  have hbA : F.embedding b ∈ A := hb
  have hbA' : F.embedding b' ∈ A := hb'
  have hb0 : F.embedding b ≠ 0 := by
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hub
    exact (map_ne_zero F.embedding).mpr hub.2.1
  have hb0' : F.embedding b' ≠ 0 := by
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hub'
    exact (map_ne_zero F.embedding).mpr hub'.2.1
  refine ⟨a * F.embedding b' + F.embedding b * a', A.add_mem (A.mul_mem ha hbA') (A.mul_mem hbA ha'),
    b * b', (F.degreeZero A).mul_mem hb hb', isUnitIn_mul hub hub', ?_⟩
  rw [map_mul, div_add_div _ _ hb0 hb0']

private theorem fracForm_mul (F : GradedExtension k K L) (A : Subalgebra k L) (R0 : Subalgebra k K)
    {c c' : L} (hc : ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ c = a / F.embedding b) (hc' : ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ c' = a / F.embedding b) : ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ c * c' = a / F.embedding b := by
  obtain ⟨a, ha, b, hb, hub, rfl⟩ := hc
  obtain ⟨a', ha', b', hb', hub', rfl⟩ := hc'
  refine ⟨a * a', A.mul_mem ha ha', b * b', (F.degreeZero A).mul_mem hb hb', isUnitIn_mul hub hub', ?_⟩
  rw [map_mul, div_mul_div_comm]

theorem adjoin_fraction_form (F : GradedExtension k K L) : AdjoinFractionForm F := by
  unfold AdjoinFractionForm
  intro A R0 hR0 c hc
  have hR0' : ∃ p : Ideal ↥(F.degreeZero A), p.IsPrime ∧
      R0 = _root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p := hR0
  obtain ⟨p, -, hR0eq⟩ := hR0'
  have memR0 : ∀ x : K,
      x ∈ Algebra.adjoin k ((F.degreeZero A : Set K) ∪ {x | ∃ b ∉ p, x = (↑b)⁻¹}) → x ∈ R0 := by
    intro x hx
    rw [hR0eq]
    exact hx
  have hA : ∀ x ∈ A, ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ x = a / F.embedding b :=
    fun x hx => ⟨x, hx, 1, (F.degreeZero A).one_mem, isUnitIn_one R0, by rw [map_one, div_one]⟩
  have hR : ∀ r ∈ R0, ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ F.embedding r = a / F.embedding b := by
    intro r hr
    have hr' : r ∈ Algebra.adjoin k ((F.degreeZero A : Set K) ∪ {x | ∃ b ∉ p, x = (↑b)⁻¹}) := by
      rw [hR0eq] at hr
      exact hr
    refine Algebra.adjoin_induction (p := fun x _ => ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ F.embedding x = a / F.embedding b) ?_ ?_ ?_ ?_ hr'
    · intro x hx
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact hA _ hx
      · have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R0 (b : K) := by
          unfold _root_.Desingularization.LogRegularModels.IsUnitIn
          refine ⟨memR0 _ (Algebra.subset_adjoin (Set.mem_union_left _ b.2)), ?_,
            memR0 _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hb, rfl⟩))⟩
          intro h
          have hb0 : b = 0 := Subtype.ext (by simpa using h)
          exact hb (by rw [hb0]; exact p.zero_mem)
        exact ⟨1, A.one_mem, b, b.2, hu, by rw [map_inv₀, one_div]⟩
    · intro r
      exact hA _ (by rw [AlgHom.commutes]; exact A.algebraMap_mem r)
    · intro x y _ _ hx hy
      rw [map_add]
      exact fracForm_add F A R0 hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact fracForm_mul F A R0 hx hy
  refine Algebra.adjoin_induction (p := fun x _ => ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ x = a / F.embedding b) ?_ ?_ ?_ ?_ hc
  · intro x hx
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · exact hR r hr
    · exact hA x hx
  · intro r
    exact hA _ (A.algebraMap_mem r)
  · intro x y _ _ hx hy
    exact fracForm_add F A R0 hx hy
  · intro x y _ _ hx hy
    exact fracForm_mul F A R0 hx hy

end Desingularization.WeakFactorization.QuotientsAsBlowups
