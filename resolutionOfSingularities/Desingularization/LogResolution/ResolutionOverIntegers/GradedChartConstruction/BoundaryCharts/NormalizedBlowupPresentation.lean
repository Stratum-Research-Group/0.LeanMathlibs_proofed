import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.NormalizedBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductAffineSpaceNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NormalizedBlowupDomination

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts

universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isLocalSubalgebra_of_isUnitIn_or_one_sub (R : Subalgebra k L) (h : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R) : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R := by
  intro x hx y hy hu
  obtain ⟨hm, hne, hinv⟩ := hu
  have ha : x * (x + y)⁻¹ ∈ R := R.mul_mem hx hinv
  rcases h _ ha with h1 | h1
  · left
    have e : x = x * (x + y)⁻¹ * (x + y) := by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [e]
    exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_mul_iff ha hm).2 ⟨h1, ⟨hm, hne, hinv⟩⟩
  · right
    have e : y = (1 - x * (x + y)⁻¹) * (x + y) := by
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]; ring
    rw [e]
    exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_mul_iff (R.sub_mem R.one_mem ha) hm).2 ⟨h1, ⟨hm, hne, hinv⟩⟩

theorem isUnitIn_of_dominates {R1 R0 : Subalgebra k L} (h : Dominates R1 R0) {x : L} (hx : x ∈ R0) (hu : IsUnitIn R1 x) : IsUnitIn R0 x := by
  by_contra hn
  exact (h.2 ⟨hx, hn⟩).2 hu

theorem exists_finset_subset_spanIn_of_subset (R : Subalgebra k L) (M : Set L) (F : Finset L) (hS : (F : Set L) ⊆ spanIn R M) :
    ∃ T : Finset L, (T : Set L) ⊆ M ∧ (F : Set L) ⊆ spanIn R (T : Set L) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a F _ ih =>
    obtain ⟨T, hTM, hFT⟩ := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
    obtain ⟨T', hT'M, haT'⟩ := Submodule.mem_span_finite_of_mem_span (R := R) (hS (Finset.mem_insert_self a F))
    refine ⟨T ∪ T', by rw [Finset.coe_union]; exact Set.union_subset hTM hT'M, ?_⟩
    intro x hx
    rw [Finset.coe_insert] at hx
    rcases hx with rfl | hx
    · exact Submodule.span_mono (R := R) (by rw [Finset.coe_union]; exact Set.subset_union_right) haT'
    · exact Submodule.span_mono (R := R) (by rw [Finset.coe_union]; exact Set.subset_union_left) (hFT hx)

theorem exists_fin_range_eq_of_nonempty (T : Finset L) (hT : T.Nonempty) : ∃ (r : ℕ) (g : Fin (r + 1) → L), Set.range g = (T : Set L) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hT)
  let e := T.equivFin.trans (finCongr hr)
  refine ⟨r, fun i => (e.symm i : L), ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact (e.symm i).2
  · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NormalizedBlowupDomination
