import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableFormLevel
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalBaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordinatesPullback
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupFunctionField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

private theorem coe_eq_span_one {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    (R : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {(1 : K)} := by
  ext x
  constructor
  · intro hx
    have hx1 : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
    rw [hx1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro hx
    exact span_subset_subalgebra_of_subset R _ (by simpa using R.one_mem) hx

theorem semistableRefinementExists_of_monomialRefinement (p : ℕ) [Fact p.Prime] {kk : Type u} [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk)
    (hX : FieldFormExists.{u}) (hOV : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.OpenSubspaceIsVariety g.vE)
    (hNV : ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J)) (hSS : ExistsSemistableMonomialRefinement g) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SemistableRefinementExists g.vE := by
  intro K _ _ j F W V hW hVW hG
  classical
  obtain ⟨J, hJ, rfl⟩ := hW
  by_cases hne : V.Nonempty
  swap
  · refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V (fun R => (R : Set K)), ⟨fun R => (R : Set K), ?_, fun R hR => absurd ⟨R, hR⟩ hne, rfl⟩, ?_⟩
    · intro A _ _
      exact ⟨{1}, Set.finite_singleton _, by simpa using A.one_mem, ⟨1, rfl, one_ne_zero⟩, fun R _ => coe_eq_span_one R⟩
    · rintro R' ⟨R, hR, -⟩
      exact absurd ⟨R, hR⟩ hne
  have hWvar : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X J) := hNV K F.X J F.var hJ.1
  have hVvar : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V := hOV K V _ hWvar hVW hne
  have hF := isFunctionField_of_equivariantVariety F
  obtain ⟨L₁⟩ := nonempty_functionFieldForm hX hF
  have hdomV : ∀ R ∈ V, ∃ RX ∈ F.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R RX := fun R hR => exists_dominates_of_mem_normalizedBlowup (hVW.1 hR)
  have hG' : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R := fun R hR => by
    obtain ⟨RX, hX, hd⟩ := hdomV R hR
    exact (hasLogCoordinates_pullback_iff F hX hd).1 (hG R hR)
  obtain ⟨L₀, L, 𝔨, -, -, h3, h4, -, -, h7⟩ :=
    hSS 1 (fun _ => K) (fun _ => V) (fun _ => hF) (fun _ => hVvar) (fun _ => hG') (fun _ => L₁)
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V (𝔨 0), ⟨𝔨 0, (h3 0).1, fun R hR => ?_, rfl⟩, fun R' hR' => ?_⟩
  · obtain ⟨RX, hX, hd⟩ := hdomV R hR
    exact (isMonomialIdeal_pullback_iff F hX hd _).2 (h4 0 R hR)
  · obtain ⟨RX, hX, hd⟩ := exists_dominates_of_mem_normalizedBlowup_normalizedBlowup hVW.1 hR'
    rw [isSemistableAt_pullback_iff F hX hd]
    by_cases hv : IsVertical g R'
    · obtain ⟨hP, hss⟩ := h7 0 R' hR' hv
      obtain ⟨A, -, hRA, -⟩ := exists_isAffineChart_of_mem (h3 0).2.2 hR'
      exact exists_logCoordinates_isSemistable_of_charP p (L 0) hF R' hv hP (exists_submodule_eq_nonunitsIn_of_mem_spec hRA) (isSemistableAtLevel_of_isSemistableForm hss (uniformizerForm_mem_nonunitsIn_restrictSubalgebra (L 0) R' hv))
    · have hRV := mem_of_mem_normalizedBlowup_of_not_isVertical V (𝔨 0) hVvar (h3 0).1 (h3 0).2.1 R' hR' hv
      obtain ⟨C⟩ := hG' R' hRV
      exact ⟨C, Or.inl (numVertices_eq_zero_of_not_isVertical C hv)⟩

end Desingularization.SemistableReduction.LevelIdeals
