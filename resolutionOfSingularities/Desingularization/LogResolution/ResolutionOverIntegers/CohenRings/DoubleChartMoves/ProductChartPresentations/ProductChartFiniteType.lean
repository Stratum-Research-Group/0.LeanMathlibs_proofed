import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.GradedSectionHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace ProductChartMembership

variable {kb Kb KY : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY] {N1 : ℕ}
  (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) (Rb : Subalgebra kb Kb) (h : KY)

theorem map_mem_productChart {a : Kb} (ha : a ∈ Rb) : ib a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))

theorem generator_mem_productChart (i : Fin N1) : β i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem inv_mem_productChart : h⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h :=
  Algebra.subset_adjoin (Or.inr rfl)

end ProductChartMembership

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ProductChartMembership in
theorem productChartIsFGWithFractionField : ProductChartIsFGWithFractionField.{u} := by
  intro kb Kb KY _ _ _ _ _ N1 ib β Rb h hfg hfrac htop
  constructor
  · obtain ⟨s, hs⟩ := hfg
    rw [Subalgebra.fg_def]
    refine ⟨ib '' (s : Set Kb) ∪ Set.range β ∪ {h⁻¹},
      ((s.finite_toSet.image _).union (Set.finite_range β)).union (Set.finite_singleton _), ?_⟩
    apply le_antisymm
    · apply Algebra.adjoin_le
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact map_mem_productChart ib β Rb h (hs ▸ Algebra.subset_adjoin hx)
      · rintro _ ⟨i, rfl⟩
        exact generator_mem_productChart ib β Rb h i
      · rintro _ rfl
        exact inv_mem_productChart ib β Rb h
    · apply Algebra.adjoin_le
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        have hx' : ib x ∈ Rb.map ib := ⟨x, hx, rfl⟩
        rw [← hs, ← Algebra.adjoin_image] at hx'
        exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) hx'
      · rintro _ ⟨i, rfl⟩
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · rintro _ rfl
        exact Algebra.subset_adjoin (Or.inr rfl)
  · intro x
    have hle : (⊤ : IntermediateField kb KY) ≤
        IntermediateField.adjoin kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h : Set KY) := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      refine Set.union_subset ?_ ?_
      · rintro _ ⟨y, rfl⟩
        obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac y
        rw [map_div₀]
        exact div_mem (IntermediateField.subset_adjoin _ _ (map_mem_productChart ib β Rb h ha))
          (IntermediateField.subset_adjoin _ _ (map_mem_productChart ib β Rb h hb))
      · rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ (generator_mem_productChart ib β Rb h i)
    have hx := hle (IntermediateField.mem_top (x := x))
    rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
    obtain ⟨r, hr, t, ht, rfl⟩ := hx
    by_cases ht0 : t = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [ht0]⟩
    · exact ⟨r, hr, t, ht, ht0, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
