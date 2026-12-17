import Desingularization.WeakFactorization.WeightedModels.IdealProducts
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
open scoped Pointwise

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def localizedChart (F : GradedExtension k K L) (R : Subalgebra k K) (A : Subalgebra k L) : Subalgebra k L :=
  Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A : Set L))

def degreePart (F : GradedExtension k K L) (A : Subalgebra k L) (l : ℤ) : Set K := {h | F.embedding h * F.gradingElement ^ l ∈ A}

theorem gradingElement_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

private theorem aux_isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x)
    (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨R.mul_mem hx1 hy1, mul_ne_zero hx2 hy2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hx3 hy3

private theorem aux_embedding_ne_zero (F : GradedExtension k K L) {s : K} (hs : s ≠ 0) : F.embedding s ≠ 0 :=
  (map_ne_zero F.embedding).mpr hs

theorem localizedChart_eq_div [Desingularization.PerfectBaseField k] (F : GradedExtension k K L) {R : Subalgebra k K} {A : Subalgebra k L}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) {x : L} (hx : x ∈ localizedChart F R A) :
    ∃ a ∈ A, ∃ s ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R s ∧ x = a / F.embedding s := by
  obtain ⟨p, _, hRe⟩ := hR
  have hD : ∀ {s : K}, s ∈ F.degreeZero A → F.embedding s ∈ A := fun h => h
  have one_unit : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 :=
    ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  let T : Subalgebra k L :=
    { carrier := {x | ∃ a ∈ A, ∃ s ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R s ∧ x = a / F.embedding s}
      mul_mem' := by
        rintro _ _ ⟨a, ha, s, hs, hsu, rfl⟩ ⟨a', ha', s', hs', hsu', rfl⟩
        exact ⟨a * a', A.mul_mem ha ha', s * s', (F.degreeZero A).mul_mem hs hs',
          aux_isUnitIn_mul hsu hsu', by rw [map_mul, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, s, hs, hsu, rfl⟩ ⟨a', ha', s', hs', hsu', rfl⟩
        refine ⟨a * F.embedding s' + F.embedding s * a', A.add_mem (A.mul_mem ha (hD hs')) (A.mul_mem (hD hs) ha'),
          s * s', (F.degreeZero A).mul_mem hs hs', aux_isUnitIn_mul hsu hsu', ?_⟩
        rw [map_mul, div_add_div _ _ (aux_embedding_ne_zero F hsu.2.1) (aux_embedding_ne_zero F hsu'.2.1)]
      algebraMap_mem' := fun c => ⟨algebraMap k L c, A.algebraMap_mem c, 1, (F.degreeZero A).one_mem, one_unit,
        by rw [map_one, div_one]⟩ }
  have memT : ∀ y, y ∈ T ↔ ∃ a ∈ A, ∃ s ∈ F.degreeZero A,
      _root_.Desingularization.LogRegularModels.IsUnitIn R s ∧ y = a / F.embedding s := fun _ => Iff.rfl
  have hRT : ∀ r ∈ R, F.embedding r ∈ T := by
    intro r hr
    rw [hRe] at hr
    refine Algebra.adjoin_le (S := T.comap F.embedding) ?_ hr
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact (memT _).mpr ⟨F.embedding y, hy, 1, (F.degreeZero A).one_mem, one_unit, by rw [map_one, div_one]; rfl⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
      refine (memT _).mpr ⟨1, A.one_mem, b, b.2, ⟨?_, hb0, ?_⟩, ?_⟩
      · rw [hRe]; exact Algebra.subset_adjoin (Or.inl b.2)
      · rw [hRe]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      · rw [map_inv₀, one_div]; rfl
  have hCT : localizedChart F R A ≤ T := by
    apply Algebra.adjoin_le
    rintro y (⟨r, hr, rfl⟩ | hy)
    · exact hRT r hr
    · exact (memT _).mpr ⟨y, hy, 1, (F.degreeZero A).one_mem, one_unit, by rw [map_one, div_one]⟩
  exact (memT x).mp (hCT hx)

theorem isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨R.mul_mem hx1 hy1, mul_ne_zero hx2 hy2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hx3 hy3

theorem embedding_ne_zero (F : GradedExtension k K L) {s : K} (hs : s ≠ 0) : F.embedding s ≠ 0 := by
  exact (map_ne_zero F.embedding).mpr hs

theorem embedding_mem_localizedChart (F : GradedExtension k K L) {R : Subalgebra k K} (A : Subalgebra k L) {r : K} (hr : r ∈ R) :
    F.embedding r ∈ localizedChart F R A := by
  exact Algebra.subset_adjoin (Or.inl ⟨r, hr, rfl⟩)

theorem mem_spanIn_degreePart [Desingularization.PerfectBaseField k] (F : GradedExtension k K L) {R : Subalgebra k K} {A : Subalgebra k L}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) {g : K} {l : ℤ} (hx : F.embedding g * F.gradingElement ^ l ∈ localizedChart F R A) :
    g ∈ _root_.Desingularization.LogRegularModels.spanIn R (degreePart F A l) := by
  obtain ⟨a, ha, s, _, hsu, hx'⟩ := localizedChart_eq_div F hR hx
  have hs0 : F.embedding s ≠ 0 := embedding_ne_zero F hsu.2.1
  have hmem : g * s ∈ degreePart F A l := by
    show F.embedding (g * s) * F.gradingElement ^ l ∈ A
    have he : F.embedding (g * s) * F.gradingElement ^ l = a := by
      rw [map_mul, mul_right_comm, hx', div_mul_cancel₀ _ hs0]
    rw [he]
    exact ha
  have hg : g = (⟨s⁻¹, hsu.2.2⟩ : R) • (g * s) := by
    rw [Subalgebra.smul_def]
    show g = s⁻¹ * (g * s)
    rw [mul_left_comm, inv_mul_cancel₀ hsu.2.1, mul_one]
  show g ∈ (Submodule.span R (degreePart F A l) : Set K)
  rw [SetLike.mem_coe, hg]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

theorem mem_spec_of_mem_spec_localizedChart [Desingularization.PerfectBaseField k] (F : GradedExtension k K L) {R : Subalgebra k K} {A : Subalgebra k L}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) {R' : Subalgebra k L} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec (localizedChart F R A)) : R' ∈ _root_.Desingularization.LogRegularModels.spec A := by
  obtain ⟨q, hq, rfl⟩ := hR'
  have hAC : A ≤ localizedChart F R A := fun a ha => Algebra.subset_adjoin (Or.inr ha)
  let ι := Subalgebra.inclusion hAC
  have hunit : ∀ s, _root_.Desingularization.LogRegularModels.IsUnitIn R s → ∀ hs : F.embedding s ∈ A,
      ι ⟨F.embedding s, hs⟩ ∉ q := by
    intro s hsu hs hmem
    have hinv : F.embedding s⁻¹ ∈ localizedChart F R A := embedding_mem_localizedChart F A hsu.2.2
    have h1 : ι ⟨F.embedding s, hs⟩ * ⟨F.embedding s⁻¹, hinv⟩ = 1 := by
      apply Subtype.ext
      show F.embedding s * F.embedding s⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hsu.2.1, map_one]
    apply hq.ne_top
    rw [Ideal.eq_top_iff_one, ← h1]
    exact q.mul_mem_right _ hmem
  have := hq
  refine ⟨q.comap ι, Ideal.IsPrime.comap ι, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro y (hy | ⟨c, hc, rfl⟩)
    · obtain ⟨a, ha, s, hs, hsu, rfl⟩ := localizedChart_eq_div F hR hy
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha))
        (Algebra.subset_adjoin (Or.inr ⟨⟨F.embedding s, hs⟩, hunit s hsu hs, rfl⟩))
    · obtain ⟨a, ha, s, hs, hsu, hca⟩ := localizedChart_eq_div F hR c.2
      have hanot : (⟨a, ha⟩ : A) ∉ q.comap ι := by
        intro hmem
        rw [Ideal.mem_comap] at hmem
        have he : ι ⟨a, ha⟩ = c * ι ⟨F.embedding s, hs⟩ := by
          apply Subtype.ext
          show a = (c : L) * F.embedding s
          rw [hca, div_mul_cancel₀ _ (embedding_ne_zero F hsu.2.1)]
        rw [he] at hmem
        rcases hq.mem_or_mem hmem with h | h
        · exact hc h
        · exact hunit s hsu hs h
      have hci : (c : L)⁻¹ = F.embedding s * ((⟨a, ha⟩ : A) : L)⁻¹ := by
        rw [hca, inv_div, div_eq_mul_inv]
      rw [hci]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hs))
        (Algebra.subset_adjoin (Or.inr ⟨⟨a, ha⟩, hanot, rfl⟩))
  · apply Algebra.adjoin_le
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (hAC hy))
    · exact Algebra.subset_adjoin (Or.inr ⟨ι b, hb, rfl⟩)

end

end Desingularization.WeakFactorization.WeightedModels
