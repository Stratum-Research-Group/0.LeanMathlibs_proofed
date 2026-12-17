import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientDefs
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
namespace Desingularization.SemistableReduction.BallFamilies.WallQuotient
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ Desingularization.LogRegularModels.spanIn R T := fun _ h => Submodule.subset_span h

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ Desingularization.LogRegularModels.spanIn R T') : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R T' := by
  unfold Desingularization.LogRegularModels.spanIn at *
  exact Submodule.span_le.mpr h

lemma spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R T' :=
  spanIn_subset_of_subset_spanIn (h.trans subset_spanIn)

lemma zero_mem_spanIn {R : Subalgebra k K} {T : Set K} : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R T := Submodule.zero_mem _

lemma add_mem_spanIn {R : Subalgebra k K} {T : Set K} {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) (hy : y ∈ Desingularization.LogRegularModels.spanIn R T) :
    x + y ∈ Desingularization.LogRegularModels.spanIn R T := Submodule.add_mem _ hx hy

lemma mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R T := by
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R T := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma spanIn_induction {R : Subalgebra k K} {T : Set K} {p : K → Prop} (h0 : p 0) (hT : ∀ x ∈ T, p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ r ∈ R, ∀ x, p x → p (r * x)) {x : K}
    (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) : p x := by
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT x h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact hmul r r.2 x hx

lemma spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ Desingularization.LogRegularModels.spanIn S T') :
    Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T' := fun x hx =>
  spanIn_induction zero_mem_spanIn h (fun _ _ => add_mem_spanIn) (fun r hr _ hx => mul_mem_spanIn (hRS hr) hx) hx

lemma spanIn_spanIn_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {T : Set K} : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (spanIn_subset_spanIn_of_le hRS subset_spanIn)
  · exact spanIn_mono subset_spanIn

lemma spanIn_union_subset {R : Subalgebra k K} {T T' U : Set K} (h : T ⊆ Desingularization.LogRegularModels.spanIn R U) (h' : T' ⊆ Desingularization.LogRegularModels.spanIn R U) :
    Desingularization.LogRegularModels.spanIn R (T ∪ T') ⊆ Desingularization.LogRegularModels.spanIn R U := spanIn_subset_of_subset_spanIn (Set.union_subset h h')

end Desingularization.SemistableReduction.BallFamilies.WallQuotient
