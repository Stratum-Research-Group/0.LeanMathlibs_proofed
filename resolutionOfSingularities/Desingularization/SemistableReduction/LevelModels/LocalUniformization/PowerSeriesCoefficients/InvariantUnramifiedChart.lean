import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnramifiedMonomialSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace ExistsInvariantUnramifiedChart
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_finite_le_adjoin {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}
    (D : HomogeneousLogCoordinates i μ M g R') (E : Subalgebra vk.integer K') (hE : E.FG) (hinv : IsWeightInvariant i μ E) (hER : E ≤ R') :
    ∃ C : Set K', C.Finite ∧ C ⊆ (R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer) ∧
      E ≤ Algebra.adjoin vk.integer (C ∪ term D.χ '' extendedExponentMonoid D.vertexMonoid D.c) := by
  obtain ⟨t, ht⟩ := hE
  have hG : ∀ x ∈ {x | x ∈ E ∧ IsWeightHomogeneous i μ x}, ∃ C : Set K', C.Finite ∧ C ⊆ (R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer) ∧
      x ∈ Algebra.adjoin vk.integer (C ∪ term D.χ '' extendedExponentMonoid D.vertexMonoid D.c) := by
    rintro x ⟨hxE, l, hl⟩
    have h1 := D.span l x (hER hxE) hl
    have hsub : {h | ∃ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk D.t) D.c, D.wt x.2 = l ∧ h = term D.χ x} ⊆ term D.χ '' extendedExponentMonoid D.vertexMonoid D.c := by
      rintro h ⟨x, hx, -, rfl⟩
      exact ⟨x, hx, rfl⟩
    exact exists_finite_subset_mem_adjoin_union_of_mem_span _ _ (Submodule.span_mono hsub h1)
  obtain ⟨C, hC, hCR, hCt⟩ := exists_finite_subset_forall_mem_adjoin_union ((R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer)) (term D.χ '' extendedExponentMonoid D.vertexMonoid D.c) t
    (fun x hx => exists_finite_subset_mem_adjoin_union_of_mem_submoduleSpan _ _ _ hG (hinv x (ht ▸ Algebra.subset_adjoin hx)))
  refine ⟨C, hC, hCR, ?_⟩
  rw [← ht]
  exact Algebra.adjoin_le fun x hx => hCt x hx
end ExistsInvariantUnramifiedChart

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart in
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] in
theorem existsInvariantUnramifiedChart_of_torificMonoidFinite (hB : SpecLocalizationProperties vk) (hGr : InvariantChartComapIsChart vk) (hT : TorificMonoidFiniteAndSplitWithConstants vk) (_hGC : LogCharts.LogChartNearGoodPoint vk) : ExistsInvariantUnramifiedChart vk := by
  intro K K' _ _ _ _ i μ E M c g hS R' hR' D
  obtain ⟨⟨S, hS1, hS2⟩, -, -⟩ :=
    hT D.r D.c M D.m D.t D.wt D.q D.m₁ D.vert hS.pos D.hq D.hm.1 D.hm.2.1 D.hm.2.2
  obtain ⟨hE0, -, hspec, -⟩ := hGr K K' i μ E M c hS.tr hS.top hS.pos hS.chart hS.inv hS.unit
  have hR0 : R'.comap (i.restrictScalars vk.integer) ∈ spec (E.comap (i.restrictScalars vk.integer)) := hspec R' hR'
  have hER : E ≤ R' := (hB.spec_iff.mp hR').2.1
  obtain ⟨C, hC, hCR, hEC⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.exists_finite_le_adjoin D E hS.chart.1 hS.inv hER
  have hTR : i ⁻¹' C ∪ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.termBelow D '' (S : Set (k × ExponentLattice D.r D.c)) ∪ Set.range D.W) ⊆ R'.comap (i.restrictScalars vk.integer) := by
    rintro r (hr | ⟨s, hs, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨r', hr', he⟩ := Subalgebra.mem_map.mp (hCR hr)
      have he' : i r' = i r := he
      rw [← _root_.Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.inj i he']
      exact hr'
    · exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.termBelow_mem_comap D s (hS1 s (Finset.mem_coe.1 hs)).1 (hS1 s (Finset.mem_coe.1 hs)).2
    · have := (D.res.1 (MvPolynomial.X l) (LogCharts.LogChartsNearGoodPoints.isPrimitive_X l)).1
      simpa using this
  obtain ⟨s', hs'E, hs'U, hTs'⟩ := hB.spread hR0
    ((hC.preimage (_root_.Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.inj i).injOn).union ((S.finite_toSet.image _).union (Set.finite_range _))) hTR
  obtain ⟨hAch, hAspec⟩ := hB.away_chart hE0 hs'E hs'U.2.1
  have hR0A : R'.comap (i.restrictScalars vk.integer) ∈ spec (away (E.comap (i.restrictScalars vk.integer)) s') := by
    rw [hAspec]; exact ⟨hR0, hs'U⟩
  have hAR : away (E.comap (i.restrictScalars vk.integer)) s' ≤ R'.comap (i.restrictScalars vk.integer) :=
    (hB.spec_iff.mp hR0A).2.1
  have hPA : monomialSubalgebra vk (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.characterBelow D) {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W ≤ away (E.comap (i.restrictScalars vk.integer)) s' :=
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.monomialSubalgebra_le D S (fun s hs => (hS1 s hs).2) hS2 _ (fun s hs => hTs' (Or.inr (Or.inl ⟨s, Finset.mem_coe.2 hs, rfl⟩)))
      (fun l => hTs' (Or.inr (Or.inr ⟨l, rfl⟩)))
  obtain ⟨s, hsA, hsU, hUn⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.exists_isUnramifiedOver_away_of_formallyUnramified hB hAch hR0A hPA hAR (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.formallyUnramified_monomialSubalgebra D hB ⟨_, hE0, hR0⟩ (hPA.trans hAR))
  obtain ⟨hA0ch, hA0spec⟩ := hB.away_chart hAch hsA hsU.2.1
  have hR0A0 : R'.comap (i.restrictScalars vk.integer) ∈ spec (away (away (E.comap (i.restrictScalars vk.integer)) s') s) := by
    rw [hA0spec]; exact ⟨hR0A, hsU⟩
  have hA0R : away (away (E.comap (i.restrictScalars vk.integer)) s') s ≤ R'.comap (i.restrictScalars vk.integer) :=
    (hB.spec_iff.mp hR0A0).2.1
  refine ⟨away (away (E.comap (i.restrictScalars vk.integer)) s') s, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.characterBelow D, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart.apply_characterBelow D, hA0ch, hR0A0, hUn, ?_⟩
  refine hB.mid hR' (le_trans hEC (Algebra.adjoin_le (Set.union_subset ?_ ?_))) (Algebra.adjoin_le (Set.union_subset ?_ ?_))
  · intro x hx
    obtain ⟨r, -, he⟩ := Subalgebra.mem_map.mp (hCR hx)
    have he' : i r = x := he
    have hr : r ∈ i ⁻¹' C := by rw [Set.mem_preimage, he']; exact hx
    refine Algebra.subset_adjoin (Or.inl ⟨r, ?_, he'⟩)
    exact Algebra.subset_adjoin (Or.inl (hTs' (Or.inl hr)))
  · intro x hx
    exact Algebra.subset_adjoin (Or.inr hx)
  · rintro x ⟨r, hr, rfl⟩
    exact hA0R hr
  · rintro x ⟨y, hy, rfl⟩
    exact D.mem y hy
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
