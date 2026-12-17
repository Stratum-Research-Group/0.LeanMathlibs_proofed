import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpenSubspace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_finite_subcover_of_isSeparatedVariety (hb : SpecLocalizationProperties vk) {W : ModelSpace vk K} {ι : Type u} (U : ι → ModelSpace vk K) (hW : IsSeparatedVariety W)
    (hU : ∀ i, IsOpenSubspace (U i) W) : ∃ s : Set ι, s.Finite ∧ ⋃ i, U i = ⋃ i ∈ s, U i := by
  obtain ⟨⟨sA, hsA, -, hcs, hWeq⟩, -⟩ := hW
  have key : ∀ A ∈ sA, ∃ t : Set ι, t.Finite ∧ ∀ R ∈ spec A, ∀ i, R ∈ U i → ∃ i' ∈ t, R ∈ U i' := by
    intro A hA
    obtain ⟨T', hT'T, hT'f, hT'⟩ := hb.qc (hcs A hA)
      (T := {f | f ∈ A ∧ f ≠ 0 ∧ ∃ i, spec (away A f) ⊆ U i}) (fun f hf => hf.1)
    have hch : ∀ f ∈ T', ∃ i, spec (away A f) ⊆ U i := fun f hf => (hT'T hf).2.2
    choose c hc using hch
    have := hT'f.to_subtype
    refine ⟨Set.range (fun x : T' => c x.1 x.2), Set.finite_range _, ?_⟩
    intro R hR i hRi
    obtain ⟨f, hf, hfR, hfU⟩ := exists_away_subset_of_isOpenSubspace hb (hU i) hRi (hcs A hA) hR
    obtain ⟨f', hf', hf'R⟩ := hT' R hR ⟨f, ⟨hf, hfR.2.1, i, hfU⟩, hfR⟩
    refine ⟨c f' hf', ⟨⟨f', hf'⟩, rfl⟩, hc f' hf' ?_⟩
    rw [(hb.away_chart (hcs A hA) (hT'T hf').1 (hT'T hf').2.1).2]
    exact ⟨hR, hf'R⟩
  choose! t ht using key
  refine ⟨⋃ A ∈ sA, t A, hsA.biUnion fun A hA => (ht A hA).1, ?_⟩
  apply Set.Subset.antisymm
  · intro R hR
    obtain ⟨i, hRi⟩ := Set.mem_iUnion.mp hR
    have hRW := (hU i).1 hRi
    rw [hWeq] at hRW
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hRW
    obtain ⟨i', hi', hRi'⟩ := (ht A hA).2 R hRA i hRi
    exact Set.mem_iUnion₂.mpr ⟨i', Set.mem_biUnion hA hi', hRi'⟩
  · exact Set.iUnion₂_subset fun i _ => Set.subset_iUnion U i

theorem exists_finite_chart_cover (hb : SpecLocalizationProperties vk) {W V : ModelSpace vk K} (hW : IsSeparatedVariety W) (hVW : V ⊆ W)
    (P : Subalgebra vk.integer K → Prop) (hP : ∀ R ∈ V, ∃ A, IsAffineChart A ∧ P A ∧ R ∈ spec A ∧ spec A ⊆ V) :
    ∃ s : Set (Subalgebra vk.integer K), s.Finite ∧ (∀ A ∈ s, IsAffineChart A ∧ P A) ∧ V = ⋃ A ∈ s, spec A := by
  classical
  let U : Subalgebra vk.integer K → ModelSpace vk K := fun A => if IsAffineChart A ∧ P A ∧ spec A ⊆ V then spec A else ∅
  have hU : ∀ A, IsOpenSubspace (U A) W := by
    intro A
    by_cases h : IsAffineChart A ∧ P A ∧ spec A ⊆ V
    · simp only [U, if_pos h]
      exact ⟨h.2.2.trans hVW, fun R hR => ⟨A, h.1, hR, le_rfl⟩⟩
    · simp only [U, if_neg h]
      exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨s, hs, heq⟩ := exists_finite_subcover_of_isSeparatedVariety hb U hW hU
  refine ⟨{A ∈ s | IsAffineChart A ∧ P A ∧ spec A ⊆ V}, hs.subset (Set.sep_subset _ _),
    fun A hA => ⟨hA.2.1, hA.2.2.1⟩, ?_⟩
  apply Set.Subset.antisymm
  · intro R hR
    obtain ⟨A, hA, hPA, hRA, hAV⟩ := hP R hR
    have h3 : IsAffineChart A ∧ P A ∧ spec A ⊆ V := ⟨hA, hPA, hAV⟩
    have : R ∈ ⋃ A, U A := Set.mem_iUnion.mpr ⟨A, by simp only [U, if_pos h3]; exact hRA⟩
    rw [heq] at this
    obtain ⟨B, hBs, hRB⟩ := Set.mem_iUnion₂.mp this
    by_cases h : IsAffineChart B ∧ P B ∧ spec B ⊆ V
    · simp only [U, if_pos h] at hRB
      exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBs, h⟩, hRB⟩
    · simp only [U, if_neg h] at hRB
      exact absurd hRB (Set.notMem_empty R)
  · exact Set.iUnion₂_subset fun A hA => hA.2.2.2

theorem openSubspaceIsVariety (hb : SpecLocalizationProperties vk) : OpenSubspaceIsVariety vk := by
  intro K _ _ V W hW hV hne
  obtain ⟨s, hs, hsc, heq⟩ := exists_finite_chart_cover hb hW hV.1 (fun _ => True)
    (fun R hR => let ⟨A, h1, h2, h3⟩ := hV.2 R hR; ⟨A, h1, trivial, h2, h3⟩)
  refine ⟨⟨s, hs, ?_, fun A hA => (hsc A hA).1, heq⟩,
    fun R hR R' hR' => hW.2 R (hV.1 hR) R' (hV.1 hR')⟩
  obtain ⟨R, hR⟩ := hne
  rw [heq] at hR
  obtain ⟨A, hA, -⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hA⟩

theorem exists_finite_homogeneous_chart_cover (hb : SpecLocalizationProperties vk) {j : ℕ} {G : TorusGrading vk K j} {W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    (hG : G.IsCoveredByHomogeneousCharts W) : ∃ s : Set (Subalgebra vk.integer K), s.Finite ∧ (∀ A ∈ s, IsAffineChart A ∧ G.IsHomogeneousSubalgebra A) ∧
      W = ⋃ A ∈ s, spec A :=
  exists_finite_chart_cover hb hW le_rfl G.IsHomogeneousSubalgebra hG

theorem exists_le_away_of_fg (hb : SpecLocalizationProperties vk) {A B R : Subalgebra vk.integer K} (hRA : R ∈ spec A) (hBf : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ B ≤ away A f := by
  obtain ⟨t, rfl⟩ := hBf
  obtain ⟨f, hf, hfR, htf⟩ := hb.spread hRA t.finite_toSet
    (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hfR, Algebra.adjoin_le htf⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties
