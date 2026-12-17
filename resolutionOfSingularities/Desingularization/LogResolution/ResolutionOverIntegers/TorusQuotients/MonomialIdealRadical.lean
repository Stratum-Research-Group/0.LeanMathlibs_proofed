import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialBlowupOpens
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ a : R, (a : K) * m = x := by
  show x ∈ Submodule.span R {m} ↔ _
  rw [Submodule.mem_span_singleton]
  simp only [Subalgebra.smul_def, smul_eq_mul]

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {m : K} (hm : m ∈ R) {f : K} :
    f ∈ radicalIn R {m} ↔ ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    obtain ⟨a, ha⟩ := mem_spanIn_singleton_iff.1 hn
    rw [Ideal.mem_span_singleton']
    exact ⟨a, Subtype.ext (by simp [ha])⟩
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
    refine mem_spanIn_singleton_iff.2 ⟨a, ?_⟩
    have := congrArg (fun x : R => (x : K)) ha
    simpa using this

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact (mem_radicalIn_singleton_iff hm).2 ⟨R.zero_mem, by convert (Ideal.span {(⟨m, hm⟩ : R)}).radical.zero_mem⟩
  | add a b _ _ ha hb =>
      obtain ⟨ha1, ha2⟩ := (mem_radicalIn_singleton_iff hm).1 ha
      obtain ⟨hb1, hb2⟩ := (mem_radicalIn_singleton_iff hm).1 hb
      exact (mem_radicalIn_singleton_iff hm).2 ⟨R.add_mem ha1 hb1, by
        have := Ideal.add_mem _ ha2 hb2
        exact this⟩
  | smul r a _ ha =>
      obtain ⟨ha1, ha2⟩ := (mem_radicalIn_singleton_iff hm).1 ha
      refine (mem_radicalIn_singleton_iff hm).2 ⟨?_, ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 ha1
      · have := Ideal.mul_mem_left _ r ha2
        convert this using 1

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ boundaryMonoid π R) (hb : b ∈ boundaryMonoid π R) :
    a * b ∈ boundaryMonoid π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n₁, h₁⟩ := ha.2.2 hf
  obtain ⟨-, n₂, h₂⟩ := hb.2.2 hf
  obtain ⟨c₁, hc₁⟩ := mem_spanIn_singleton_iff.1 h₁
  obtain ⟨c₂, hc₂⟩ := mem_spanIn_singleton_iff.1 h₂
  refine ⟨hfR, n₁ + n₂, mem_spanIn_singleton_iff.2 ⟨c₁ * c₂, ?_⟩⟩
  rw [pow_add, ← hc₁, ← hc₂]; push_cast; ring

theorem isMonomialIdealAt_of_subset_spanIn {π J : IdealSheaf k K} {R : Subalgebra k K} (hJ : ∃ S, J R = spanIn R S) {T : Set K}
    (hT : T ⊆ J R ∩ boundaryMonoid π R) (hle : J R ⊆ spanIn R T) : IsMonomialIdealAt π J R := by
  obtain ⟨S, hS⟩ := hJ
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · exact hle.trans (Submodule.span_mono hT)
  · intro x hx
    have hx' : x ∈ Submodule.span R (J R ∩ boundaryMonoid π R) := hx
    have hsub : J R ∩ boundaryMonoid π R ⊆ (Submodule.span R S : Set K) := fun y hy => by
      have := hy.1; rw [hS] at this; exact this
    have := Submodule.span_le.2 hsub hx'
    rw [hS]; exact this

theorem mul_right_mem_spanIn_image {R : Subalgebra k K} {S : Set K} {P g : K} (hg : g ∈ spanIn R S) :
    g * P ∈ spanIn R ((fun x => x * P) '' S) := by
  have hg' : g ∈ Submodule.span R S := hg
  show g * P ∈ Submodule.span R _
  clear hg
  induction hg' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
