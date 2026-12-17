import Desingularization.SemistableReduction.LogChartAlgebra.VarietyCharts
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_finite_subcover_of_isOpenIn (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {ι : Type u} (U : ι → Desingularization.LogRegularModels.Model k K) (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (hU : ∀ i, Desingularization.LogRegularModels.IsOpenSubspace (U i) W) : ∃ s : Set ι, s.Finite ∧ ⋃ i, U i = ⋃ i ∈ s, U i := by
  obtain ⟨⟨sA, hsA, -, hcs, hWeq⟩, -⟩ := hW
  have key : ∀ A ∈ sA, ∃ t : Set ι, t.Finite ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ i, R ∈ U i → ∃ i' ∈ t, R ∈ U i' := by
    intro A hA
    obtain ⟨T', hT'T, hT'f, hT'⟩ := hb.qc (hcs A hA)
      (T := {f | f ∈ A ∧ f ≠ 0 ∧ ∃ i, Desingularization.LogRegularModels.spec (away A f) ⊆ U i}) (fun f hf => hf.1)
    have hch : ∀ f ∈ T', ∃ i, Desingularization.LogRegularModels.spec (away A f) ⊆ U i := fun f hf => (hT'T hf).2.2
    choose c hc using hch
    have := hT'f.to_subtype
    refine ⟨Set.range (fun x : T' => c x.1 x.2), Set.finite_range _, ?_⟩
    intro R hR i hRi
    obtain ⟨f, hf, hfR, hfU⟩ := exists_spec_away_subset_of_isOpenIn hb (hU i) hRi (hcs A hA) hR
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

theorem exists_finite_chart_cover_of_subset (hb : SubalgebraSpectrumProperties k) {W V : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W)
    (P : Subalgebra k K → Prop) (hP : ∀ R ∈ V, ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ P A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ V) :
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ A ∈ s, Desingularization.LogRegularModels.IsAffineChart A ∧ P A) ∧ V = ⋃ A ∈ s, Desingularization.LogRegularModels.spec A := by
  classical
  let U : Subalgebra k K → Desingularization.LogRegularModels.Model k K := fun A => if Desingularization.LogRegularModels.IsAffineChart A ∧ P A ∧ Desingularization.LogRegularModels.spec A ⊆ V then Desingularization.LogRegularModels.spec A else ∅
  have hU : ∀ A, Desingularization.LogRegularModels.IsOpenSubspace (U A) W := by
    intro A
    by_cases h : Desingularization.LogRegularModels.IsAffineChart A ∧ P A ∧ Desingularization.LogRegularModels.spec A ⊆ V
    · simp only [U, if_pos h]
      exact ⟨h.2.2.trans hVW, fun R hR => ⟨A, h.1, hR, le_rfl⟩⟩
    · simp only [U, if_neg h]
      exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨s, hs, heq⟩ := exists_finite_subcover_of_isOpenIn hb U hW hU
  refine ⟨{A ∈ s | IsAffineChart A ∧ P A ∧ Desingularization.LogRegularModels.spec A ⊆ V}, hs.subset (Set.sep_subset _ _),
    fun A hA => ⟨hA.2.1, hA.2.2.1⟩, ?_⟩
  apply Set.Subset.antisymm
  · intro R hR
    obtain ⟨A, hA, hPA, hRA, hAV⟩ := hP R hR
    have h3 : Desingularization.LogRegularModels.IsAffineChart A ∧ P A ∧ Desingularization.LogRegularModels.spec A ⊆ V := ⟨hA, hPA, hAV⟩
    have : R ∈ ⋃ A, U A := Set.mem_iUnion.mpr ⟨A, by simp only [U, if_pos h3]; exact hRA⟩
    rw [heq] at this
    obtain ⟨B, hBs, hRB⟩ := Set.mem_iUnion₂.mp this
    by_cases h : Desingularization.LogRegularModels.IsAffineChart B ∧ P B ∧ Desingularization.LogRegularModels.spec B ⊆ V
    · simp only [U, if_pos h] at hRB
      exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBs, h⟩, hRB⟩
    · simp only [U, if_neg h] at hRB
      exact absurd hRB (Set.notMem_empty R)
  · exact Set.iUnion₂_subset fun A hA => hA.2.2.2

theorem isVarietyOfIsOpen (hb : SubalgebraSpectrumProperties k) : IsVarietyOfIsOpen k := by
  intro K _ _ V W hW hV hne
  obtain ⟨s, hs, hsc, heq⟩ := exists_finite_chart_cover_of_subset hb hW hV.1 (fun _ => True)
    (fun R hR => let ⟨A, h1, h2, h3⟩ := hV.2 R hR; ⟨A, h1, trivial, h2, h3⟩)
  refine ⟨⟨s, hs, ?_, fun A hA => (hsc A hA).1, heq⟩,
    fun R hR R' hR' => hW.2 R (hV.1 hR) R' (hV.1 hR')⟩
  obtain ⟨R, hR⟩ := hne
  rw [heq] at hR
  obtain ⟨A, hA, -⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hA⟩

theorem exists_finite_invariant_chart_cover_of_invSpace (hb : SubalgebraSpectrumProperties k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (hG : G.IsCoveredByInvariantCharts W) : ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ A ∈ s, Desingularization.LogRegularModels.IsAffineChart A ∧ G.IsInvariant A) ∧
      W = ⋃ A ∈ s, Desingularization.LogRegularModels.spec A :=
  exists_finite_chart_cover_of_subset hb hW le_rfl G.IsInvariant hG

theorem exists_isUnitIn_le_away_of_mem_spec (hb : SubalgebraSpectrumProperties k) {A B R : Subalgebra k K} (hRA : R ∈ Desingularization.LogRegularModels.spec A) (hBf : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ B ≤ away A f := by
  obtain ⟨t, rfl⟩ := hBf
  obtain ⟨f, hf, hfR, htf⟩ := hb.spread hRA t.finite_toSet
    (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hfR, Algebra.adjoin_le htf⟩

end Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties
