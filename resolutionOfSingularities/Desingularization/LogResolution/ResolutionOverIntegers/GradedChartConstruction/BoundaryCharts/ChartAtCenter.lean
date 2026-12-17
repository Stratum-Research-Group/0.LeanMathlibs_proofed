import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.NormalizedBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseChart
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartAtCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mul_eq_of_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) {f : K} (hf : f ∈ localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ f * (s : K) = a := by
  unfold localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by
        have : b = 0 := Subtype.ext h
        rw [this]; exact p.zero_mem)
      exact ⟨1, b, hb, by rw [inv_mul_cancel₀ hb0]; simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * t + b * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring

theorem exists_not_mem_mul_mem_of_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) (G : Finset K)
    (hG : ∀ g ∈ G, g ∈ localizationAt A p) : ∃ s : A, s ∉ p ∧ ∀ g ∈ G, g * (s : K) ∈ A := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | insert g G _ ih =>
    obtain ⟨s, hs, hsG⟩ := ih (fun x hx => hG x (Finset.mem_insert_of_mem hx))
    obtain ⟨a, t, ht, hgt⟩ := exists_mul_eq_of_mem_localizationAt A p hp (hG g (Finset.mem_insert_self g G))
    refine ⟨s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have : x * ((s * t : A) : K) = (s : K) * (x * (t : K)) := by push_cast; ring
      rw [this, hgt]; exact mul_mem s.2 a.2
    · have : x * ((s * t : A) : K) = (x * (s : K)) * (t : K) := by push_cast; ring
      rw [this]; exact mul_mem (hsG x hx) t.2

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {s : A} (hs : s ∉ p) : (s : K) ≠ 0 := fun h =>
  hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem)

theorem isUnitIn_localizationAt_of_not_mem (A : Subalgebra k K) (p : Ideal A) {s : A} (hs : s ∉ p) : IsUnitIn (localizationAt A p) (s : K) :=
  ⟨Algebra.subset_adjoin (Or.inl s.2), coe_ne_zero_of_not_mem hs, Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩

theorem mem_adjoinInverse_of_mul_mem {A : Subalgebra k K} {s g : K} (hs0 : s ≠ 0) (hg : g * s ∈ A) : g ∈ adjoinInverse A s := by
  have : g = (g * s) * s⁻¹ := by field_simp
  rw [this]
  exact mul_mem (HomogeneousOutside.le_adjoinInverse A s hg) (HomogeneousOutside.inv_mem_adjoinInverse A s)
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartAtCenter
