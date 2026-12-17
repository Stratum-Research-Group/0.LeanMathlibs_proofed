import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelSncPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.TwoBlowupsRegularSnc
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

theorem existsTwoBlowupsRegularSncContainingSncPoints_of_toricResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) (hG : ExistsLogRegularModelContainingSncPoints k n) (hNV : GlobalPresentations.NormalizedBlowupIsVariety k)
    (hTR : GlobalPresentations.ToricResolution k) (hSR : IsRegularLocalRingOfSnc k) : ExistsTwoBlowupsRegularSncContainingSncPoints k n := by
  intro K _ _ F hPi hE
  obtain ⟨I, hQI, hgood, hkeep⟩ := hG K F hPi hE
  obtain ⟨hWvar, hWinv, -, -, -⟩ := hNV K 0 F F.X I F.var F.inv hQI.1 hQI.2.1
  have hunitI : ∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R := by
    intro R hR h1
    have h2 : (1 : K) ∈ pullback F.X F.π R := by rw [ValuationCenters.pullback_eq_of_mem F.var F.idl hR]; exact h1
    have := ValuationCenters.one_mem_spanIn_of_one_mem_radicalIn (hQI.2.2 R hR h2)
    rwa [ValuationCenters.spanIn_idealSheaf_eq F.var hQI.1 hR] at this
  obtain ⟨V', ⟨m, hmI, hmono, rfl⟩, hsnc, hV'keep⟩ := hTR K 0 F (normalizedBlowup F.X I) (normalizedBlowup F.X I) ⟨I, hQI, rfl⟩
    ⟨subset_rfl, fun R hR => ValuationCenters.exists_isAffineChart_mem_spec hWvar hR⟩ hgood
  have hV'var := (hNV K 0 F (normalizedBlowup F.X I) m hWvar hWinv hmI (ValuationCenters.isHomogeneousIdeal_of_rank_zero F.G hmI)).1
  refine ⟨I, m, hQI.1, hmI, hWvar, hV'var, hunitI, ?_, fun R hR => hSR K _ (pullback F.X F.π) hV'var R hR (hsnc R hR),
    hsnc, ?_⟩
  · intro R hR h1
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := ValuationCenters.exists_finite_spanIn_eq hWvar hmI hR
    have hfm : f ∈ m R := by rw [hS]; exact Submodule.subset_span hfS
    have hne : (m R ∩ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.monomials (pullback F.X F.π) R).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      have := hfm
      rw [hmono R hR, hE] at this
      change f ∈ Submodule.span R (∅ : Set K) at this
      rw [Submodule.span_empty, Submodule.mem_bot] at this
      exact hf0 this
    obtain ⟨g, hgm, hgM⟩ := hne
    have h2 : (1 : K) ∈ spanIn R {g} := ValuationCenters.one_mem_spanIn_of_one_mem_radicalIn (hgM.2.2 h1)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
    rw [← ha, hmono R hR]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨hgm, hgM⟩)
  · intro R hR hs
    have hRW := hkeep R hR hs
    apply hV'keep R hRW
    unfold IsSimpleNormalCrossingsAt
    rw [ValuationCenters.pullback_eq_of_mem F.var F.idl hR]
    exact hs

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
