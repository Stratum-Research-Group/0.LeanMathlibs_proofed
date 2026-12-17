import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IteratedNormalizedBlowups
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem chart_eq_normalization_adjoin_monomialTerm {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (C : LogCoordinates R (π R)) {T0 : Set K} (hf : T0.Finite)
    {s : K} (hs : s ∈ T0) (af : K → k × (Fin C.r → ℤ))
    (haf : ∀ t ∈ T0, af t ∈ C.monoid ∧ (af t).1 ≠ 0 ∧ IsUnitIn R (t / monomialTerm C.e (af t))) :
    ∃ (q : ℕ → k × (Fin C.r → ℤ)) (n : ℕ), (∀ i, q i ∈ C.monoid ∧ (q i).1 ≠ 0) ∧ normalizedBlowupChart R T0 s =
      GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪
        (fun i => monomialTerm C.e ((q i).1 / (q 0).1, (q i).2 - (q 0).2)) '' Set.Iic n)) := by
  classical
  set tl : List K := hf.toFinset.toList with htl
  let l : List K := s :: tl
  let q : ℕ → k × (Fin C.r → ℤ) := fun i => af (l.getD i s)
  have hl : ∀ i, l.getD i s ∈ T0 := by
    intro i
    rcases i with _ | i
    · simpa [l] using hs
    · show tl.getD i s ∈ T0
      by_cases hi : i < tl.length
      · rw [List.getD_eq_getElem _ _ hi]
        have hm : tl[i] ∈ tl := List.getElem_mem hi
        exact (Set.Finite.mem_toFinset hf).1 (Finset.mem_toList.1 hm)
      · rw [List.getD_eq_default _ _ (by omega)]; exact hs
  have hq0 : q 0 = af s := by simp [q, l]
  have hne : ∀ t ∈ T0, t ≠ 0 := fun t ht h0 => (haf t ht).2.2.2.1 (by rw [h0, zero_div])
  refine ⟨q, l.length, fun i => ⟨(haf _ (hl i)).1, (haf _ (hl i)).2.1⟩, ?_⟩
  unfold normalizedBlowupChart
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have htm : t ∈ tl := by rw [htl]; simpa using ht
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htm
      have hgi : l.getD (i + 1) s = t := by
        show tl.getD i s = t
        rw [List.getD_eq_getElem _ _ hi, hti]
      have ut := (haf t ht).2.2
      have us := (haf s hs).2.2
      have e : t / s = (t / monomialTerm C.e (af t)) * (s / monomialTerm C.e (af s))⁻¹ *
          monomialTerm C.e ((q (i + 1)).1 / (q 0).1, (q (i + 1)).2 - (q 0).2) := by
        rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div, hq0]
        simp only [q, hgi]
        have h1 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e (haf t ht).2.1
        have h2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e (haf s hs).2.1
        have h3 := hne t ht
        have h4 := hne s hs
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inl ut.1)) (Algebra.subset_adjoin (Or.inl us.2.2)))
        (Algebra.subset_adjoin (Or.inr ⟨i + 1, ?_, rfl⟩))
      show i + 1 ≤ tl.length + 1
      omega
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, -, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have ht := hl i
      set t := l.getD i s with ht'
      have ut := (haf t ht).2.2
      have us := (haf s hs).2.2
      have e : monomialTerm C.e ((q i).1 / (q 0).1, (q i).2 - (q 0).2) =
          (t / s) * (s / monomialTerm C.e (af s)) * (t / monomialTerm C.e (af t))⁻¹ := by
        rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div, hq0]
        have h1 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e (haf t ht).2.1
        have h2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e (haf s hs).2.1
        have h3 := hne t ht
        have h4 := hne s hs
        show monomialTerm C.e (af t) / monomialTerm C.e (af s) = _
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
        (Algebra.subset_adjoin (Or.inl us.1))) (Algebra.subset_adjoin (Or.inl ut.2.2))

end NormalizedBlowupCharts
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
