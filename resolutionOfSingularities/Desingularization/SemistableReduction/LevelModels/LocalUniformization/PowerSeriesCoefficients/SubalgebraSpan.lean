import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallQuotient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_span_singleton {R : Subalgebra vk.integer K} {x y : K} : x ∈ span R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_span {R : Subalgebra vk.integer K} {T : Set K} : T ⊆ span R T := fun _ h => Submodule.subset_span h

lemma span_subset_of_subset_span {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ span R T') : span R T ⊆ span R T' := by
  unfold span at *
  exact Submodule.span_le.mpr h

lemma span_mono {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ T') : span R T ⊆ span R T' :=
  span_subset_of_subset_span (h.trans subset_span)

lemma zero_mem_span {R : Subalgebra vk.integer K} {T : Set K} : (0 : K) ∈ span R T := Submodule.zero_mem _

lemma add_mem_span {R : Subalgebra vk.integer K} {T : Set K} {x y : K} (hx : x ∈ span R T) (hy : y ∈ span R T) :
    x + y ∈ span R T := Submodule.add_mem _ hx hy

lemma mul_mem_span {R : Subalgebra vk.integer K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R T) :
    r * x ∈ span R T := by
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R T := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma span_induction {R : Subalgebra vk.integer K} {T : Set K} {p : K → Prop} (h0 : p 0) (hT : ∀ x ∈ T, p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ r ∈ R, ∀ x, p x → p (r * x)) {x : K}
    (hx : x ∈ span R T) : p x := by
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT x h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hmul r r.2 x hx

lemma span_subset_span_of_le {R S : Subalgebra vk.integer K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ span S T') :
    span R T ⊆ span S T' := fun x hx =>
  span_induction zero_mem_span h (fun _ _ => add_mem_span) (fun r hr _ hx => mul_mem_span (hRS hr) hx) hx

lemma span_span_of_le {R S : Subalgebra vk.integer K} (hRS : R ≤ S) {T : Set K} : span S (span R T) = span S T := by
  apply Set.Subset.antisymm
  · exact span_subset_of_subset_span (span_subset_span_of_le hRS subset_span)
  · exact span_mono subset_span

lemma span_union_subset {R : Subalgebra vk.integer K} {T T' U : Set K} (h : T ⊆ span R U) (h' : T' ⊆ span R U) :
    span R (T ∪ T') ⊆ span R U := span_subset_of_subset_span (Set.union_subset h h')

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
