import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.ValuationCenters.RegularModelOfInitialFrame
import Desingularization.SemistableReduction.SchemeModels.LogResolutionProperties
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.SchemeModels.ValuationCenters.ExistenceOfCenters
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.SemistableReduction.SchemeModels.ValuationCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

theorem regularNormalCrossingsModelOfInitialFrame (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hNV : Desingularization.SemistableReduction.BallPresentations.NormalizedBlowupIsVariety k) (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k)
    (hSR : Desingularization.SemistableReduction.SchemeModels.RegularOfStrictNormalCrossings k) : Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModelOfInitialFrame k := by
  intro K _ _ F _hPU hSee
  
  have hTadm : F.IsAdmissibleIdeal F.X (fun R => (R : Set K)) :=
    Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isAdmissibleIdeal_top
  have hTst : (trivialChain F).IsStable F.X (fun R => (R : Set K)) := by
    refine ⟨hTadm, ?_⟩
    intro m hm
    simp [trivialChain] at hm
  
  obtain ⟨I, hIst, hIJ, -⟩ := hSee (fun R => (R : Set K)) (fun R => (R : Set K)) (fun R => (R : Set K))
    (fun R => (R : Set K)) (1 / 4) (1 / 2) hTst hTst hTst hTst (by norm_num) (by norm_num) (by
      intro w hw hle
      exfalso
      obtain ⟨⟨-, -, R, hRX, hc⟩, -⟩ := hw
      have h1 : (1 : ℝ) ≤ LogRegularModels.idealNorm F.X (fun R => (R : Set K)) w := by
        apply le_csSup
        · refine ⟨1, ?_⟩
          rintro t ⟨R', -, hc', f, hf, rfl⟩
          exact (hc'.2 f hf).1
        · exact ⟨R, hRX, hc, 1, R.one_mem, w.one.symm⟩
      linarith)
  have hI := hIst.1
  
  have hI1 : ∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R := by
    intro R hR h
    have hp : (1 : K) ∈ LogRegularModels.pullback F.X F.π R := by
      rw [pull_eq_self_of_mem F.var F.idl hR]; exact h
    have hs := one_mem_spanIn_of_one_mem_radical (hI.2.2 R hR hp)
    rwa [spanIn_idl_eq F.var hI.1 hR] at hs
  obtain ⟨hWnv, hWcov, -, hWkeep, -⟩ := hNV K 0 F F.X I F.var F.inv hI.1 hI.2.1
  have hdomAll : ∀ R ∈ LogRegularModels.normalizedBlowup F.X I,
      ∃ R₀ ∈ F.X, LogRegularModels.Dominates R R₀ := by
    rintro R ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩
    exact ⟨R₀, hR₀, hdom⟩
  
  have hLR : ∀ R ∈ LogRegularModels.normalizedBlowup F.X I,
      LogRegularModels.IsLogRegular (LogRegularModels.pullback F.X F.π) R := by
    intro R hR
    by_cases h1 : (1 : K) ∈ LogRegularModels.pullback F.X F.π R
    · obtain ⟨R₀, hR₀, hdom⟩ := hdomAll R hR
      have hloc := isLocalSubalgebra_of_mem hWnv hR
      have hπ : (1 : K) ∈ F.π R₀ := one_mem_of_one_mem_pullback F.var F.idl hloc hR₀ hdom h1
      have hR₀W : R₀ ∈ LogRegularModels.normalizedBlowup F.X I := hWkeep R₀ hR₀ (hI1 R₀ hR₀ hπ)
      obtain ⟨O, hO, hOR⟩ := exists_valuation_dominates hloc
      have hEq : R = R₀ := hWnv.2 R hR R₀ hR₀W O hO hOR
        (BirationalAlgebra.Localizations.dominates_trans hOR hdom)
      rw [hEq]
      show Nonempty (LogRegularModels.LogCoordinates R₀ (LogRegularModels.pullback F.X F.π R₀))
      rw [pull_eq_self_of_mem F.var F.idl hR₀]
      exact F.reg R₀ hR₀ hπ
    · obtain ⟨w, hw, hwtop, hwc⟩ :=
        exists_mem_link_hasCenter_of_one_not_mem_pullback F hWnv hdomAll hR h1
      obtain ⟨R', hR', hwc', c, -, -, -, -⟩ := hIJ w hw
      rw [center_unique hWnv hwtop hR hR' hwc hwc']
      exact ⟨c⟩
  have hOpen : LogRegularModels.IsOpenSubspace (LogRegularModels.normalizedBlowup F.X I)
      (LogRegularModels.normalizedBlowup F.X I) :=
    ⟨subset_rfl, fun R hR => exists_chart_of_mem hWnv hR⟩
  obtain ⟨V', ⟨m, hmcoh, hmmon, rfl⟩, hNC, -⟩ := hTR K 0 F (LogRegularModels.normalizedBlowup F.X I)
    (LogRegularModels.normalizedBlowup F.X I) ⟨I, hI, rfl⟩ hOpen hLR
  obtain ⟨hW2nv, -⟩ := hNV K 0 F (LogRegularModels.normalizedBlowup F.X I) m hWnv hWcov hmcoh
    (isInvariantIdeal_of_grading_zero F.G hmcoh)
  refine ⟨I, m, hI.1, hmcoh, hWnv, hW2nv, hI1, ?_, ?_, hNC⟩
  · 
    intro R hR h1
    have hmon : m R = LogRegularModels.spanIn R
        (m R ∩ LogRegularModels.monomials (LogRegularModels.pullback F.X F.π) R) := hmmon R hR
    obtain ⟨A, hA, hRA, hAW⟩ := exists_chart_of_mem hWnv hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hmcoh A hA hAW
    have hfm : f ∈ m R := by
      rw [hS R hRA]; exact Submodule.subset_span hfS
    obtain ⟨u, hum, huR, hu0, hurad⟩ :
        (m R ∩ LogRegularModels.monomials (LogRegularModels.pullback F.X F.π) R).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hmon, hne] at hfm
      simp [LogRegularModels.spanIn] at hfm
      exact hf0 hfm
    have hu1 : (1 : K) ∈ LogRegularModels.spanIn R {u} := one_mem_spanIn_of_one_mem_radical (hurad h1)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu1
    rw [hmon]
    show (1 : K) ∈ Submodule.span (↥R) (m R ∩ LogRegularModels.monomials (LogRegularModels.pullback F.X F.π) R)
    rw [← ha]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨hum, huR, hu0, hurad⟩)
  · intro R hR
    exact hSR K _ (LogRegularModels.pullback F.X F.π) hW2nv R hR (hNC R hR)
end Desingularization.SemistableReduction.SchemeModels.ValuationCenters

namespace Desingularization.SemistableReduction.SchemeModels
universe u
theorem regularNormalCrossingsModelOfInitialFrame (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hNV : Desingularization.SemistableReduction.BallPresentations.NormalizedBlowupIsVariety k) (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k)
    (_hC : Desingularization.SemistableReduction.SchemeModels.ExistsValuationCenter k) (hSR : Desingularization.SemistableReduction.SchemeModels.RegularOfStrictNormalCrossings k) : Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModelOfInitialFrame k := by
  exact Desingularization.SemistableReduction.SchemeModels.ValuationCenters.regularNormalCrossingsModelOfInitialFrame k hNV hTR hSR
end Desingularization.SemistableReduction.SchemeModels
