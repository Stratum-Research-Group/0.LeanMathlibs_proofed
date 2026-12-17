import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotientModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ spanIn R T :=
  fun _ h => Submodule.subset_span h

lemma spanIn_le {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ spanIn R T') :
    spanIn R T ⊆ spanIn R T' := by
  unfold spanIn at *
  exact Submodule.span_le.mpr h

lemma spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : spanIn R T ⊆ spanIn R T' :=
  spanIn_le (h.trans subset_spanIn)

lemma zero_mem_spanIn {R : Subalgebra k K} {T : Set K} : (0 : K) ∈ spanIn R T :=
  Submodule.zero_mem _

lemma add_mem_spanIn {R : Subalgebra k K} {T : Set K} {x y : K} (hx : x ∈ spanIn R T)
    (hy : y ∈ spanIn R T) : x + y ∈ spanIn R T :=
  Submodule.add_mem _ hx hy

lemma mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R T) :
    r * x ∈ spanIn R T := by
  have h : (⟨r, hr⟩ : R) • x ∈ Submodule.span R T := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

lemma spanIn_induction {R : Subalgebra k K} {T : Set K} {p : K → Prop} (h0 : p 0) (hT : ∀ x ∈ T, p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ r ∈ R, ∀ x, p x → p (r * x)) {x : K}
    (hx : x ∈ spanIn R T) : p x := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT x h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hmul r r.2 x hx

lemma spanIn_le_of_subalgebra_le {R S : Subalgebra k K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ spanIn S T') :
    spanIn R T ⊆ spanIn S T' := fun _ hx =>
  spanIn_induction zero_mem_spanIn h (fun _ _ => add_mem_spanIn)
    (fun _ hr _ hy => mul_mem_spanIn (hRS hr) hy) hx

lemma spanIn_spanIn {R S : Subalgebra k K} (hRS : R ≤ S) {T : Set K} :
    spanIn S (spanIn R T) = spanIn S T := by
  apply Set.Subset.antisymm
  · exact spanIn_le (spanIn_le_of_subalgebra_le hRS subset_spanIn)
  · exact spanIn_mono subset_spanIn

lemma spanIn_union_le {R : Subalgebra k K} {T T' U : Set K} (h : T ⊆ spanIn R U) (h' : T' ⊆ spanIn R U) :
    spanIn R (T ∪ T') ⊆ spanIn R U :=
  spanIn_le (Set.union_subset h h')

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
