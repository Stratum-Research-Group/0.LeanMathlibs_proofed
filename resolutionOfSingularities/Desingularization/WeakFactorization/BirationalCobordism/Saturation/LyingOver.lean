import Desingularization.WeakFactorization.BirationalCobordism.Saturation.DegreesOfChartAlgebra
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.BirationalCobordism.Saturation
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism
universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_span_singleton_iff {R : Subalgebra k L} {m x : L} : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

private lemma isUnitIn_comap_iff (i : K →ₐ[k] L) {R : Subalgebra k L} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn (R.comap i) x ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn R (i x) := by
  simp only [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1, Subalgebra.mem_comap, map_inv₀,
    ne_eq, map_eq_zero]

private lemma isUnitIn_map_iff (i : K →ₐ[k] L) {R0 : Subalgebra k K} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn (R0.map i) (i x) ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn R0 x := by
  have hinj : Function.Injective i := (i : K →+* L).injective
  have hmem : ∀ y : K, i y ∈ R0.map i ↔ y ∈ R0 := fun y => by
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact hinj hzy ▸ hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  simp only [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1, ← map_inv₀, hmem, ne_eq, map_eq_zero]

theorem isLocal_comap (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (i : K →ₐ[k] L) {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R.comap i) := by
  rw [Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra.eq_1] at hR ⊢
  intro x hx
  have h := hR (i x) hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact h

theorem isUnitIn_map (i : K →ₐ[k] L) {R0 : Subalgebra k K} {x : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R0 x) : _root_.Desingularization.LogRegularModels.IsUnitIn (R0.map i) (i x) := by
  exact (isUnitIn_map_iff i).2 hx

theorem liesOver_iff_dominates_comap (i : K →ₐ[k] L) {R : Subalgebra k L} {R0 : Subalgebra k K} :
    LiesOver i R R0 ↔ _root_.Desingularization.LogRegularModels.Dominates (R.comap i) R0 := by
  rw [LiesOver.eq_1, _root_.Desingularization.LogRegularModels.Dominates.eq_1,
    _root_.Desingularization.LogRegularModels.Dominates.eq_1, Subalgebra.map_le]
  simp only [_root_.Desingularization.LogRegularModels.nonUnits.eq_1]
  constructor
  · rintro ⟨hle, hnu⟩
    refine ⟨hle, ?_⟩
    rintro x ⟨hx, hxu⟩
    have hix : i x ∈ R0.map i := Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
    have h := hnu ⟨hix, fun hu => hxu ((isUnitIn_map_iff i).1 hu)⟩
    exact ⟨h.1, fun hu => h.2 ((isUnitIn_comap_iff i).1 hu)⟩
  · rintro ⟨hle, hnu⟩
    refine ⟨hle, ?_⟩
    rintro y ⟨hy, hyu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have h := hnu ⟨hx, fun hu => hyu ((isUnitIn_map_iff i).2 hu)⟩
    exact ⟨h.1, fun hu => h.2 ((isUnitIn_comap_iff i).2 hu)⟩

end
end Desingularization.WeakFactorization.BirationalCobordism.Saturation
