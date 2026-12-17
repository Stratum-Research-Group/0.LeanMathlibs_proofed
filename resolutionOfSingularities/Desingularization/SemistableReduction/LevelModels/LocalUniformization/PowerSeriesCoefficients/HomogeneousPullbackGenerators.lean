import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedAdjoinUnitDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isHomogeneousSubalgebra_of_hasWeight (hGrad : GradedSubalgebraProperties vk) {j : ℕ} (G0 : TorusGrading vk K' j) {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading vk K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    (hGhom : ∀ L (x : K'), x ∈ G0.pc L → ∃ e : ℤ, HasWeight i μ e x) {E : Subalgebra vk.integer K'} (hE : G0.IsHomogeneousSubalgebra E) :
    G.IsHomogeneousSubalgebra E := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hE hx
  refine Submodule.sum_mem _ fun L _ => ?_
  obtain ⟨e, he⟩ := hGhom L (c L) (hc L).1
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => e)
    (Submodule.mem_inf.mpr ⟨mem_component_of_hasWeight G hGpc e he, (hc L).2⟩)

lemma exists_homogeneous_generators_pullback_of_dominates (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hGrad : GradedSubalgebraProperties vk) {j : ℕ} {W : ModelSpace vk K'} (hW : IsSeparatedVariety W)
    (G0 : TorusGrading vk K' j) (hW0 : G0.IsCoveredByHomogeneousCharts W) {J : IdealSheaf vk K'} (hJ : IsCoherentIdealSheaf W J) (hJ0 : G0.IsHomogeneousIdeal W J)
    (G : TorusGrading vk K' 1) (hG0G : ∀ {E : Subalgebra vk.integer K'}, G0.IsHomogeneousSubalgebra E → G.IsHomogeneousSubalgebra E)
    (hHom : ∀ L (x : K'), x ∈ G0.pc L → IsHomogeneous G x)
    {D : Subalgebra vk.integer K'} (hD : GlobalPrincipalization.IsAffineChart D) (hDG : G.IsHomogeneousSubalgebra D)
    (hover : ∀ P ∈ spec D, ∃ R₂ ∈ W, Dominates P R₂) :
    ∃ S : Set K', S.Finite ∧ S ⊆ D ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty ∧
      ∀ O : Subalgebra vk.integer K', IsLocalSubalgebra O → D ≤ O → pullback W J O = span O S := by
  have hloc : ∀ P ∈ spec D, ∃ A' S', GlobalPrincipalization.IsAffineChart A' ∧ G.IsHomogeneousSubalgebra A' ∧ P ∈ spec A' ∧ S'.Finite ∧
      IsGeneratedOn A' (pullback W J) S' ∧ (∀ f ∈ S', IsHomogeneous G f) ∧ ∃ f ∈ S', f ≠ 0 := by
    intro P hP
    obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
    obtain ⟨A₂, hA₂, hA₂i, hR₂A, hA₂W⟩ := hW0 R₂ hR₂
    obtain ⟨S₂, hS₂f, hgen, hS₂h, hS₂0, ⟨f, hf⟩⟩ := hI.inv_fin hJ hJ0 hA₂ hA₂i hA₂W
    have hA₂P : A₂ ≤ P := (le_of_mem_spec hR₂A).trans hd₂.1
    obtain ⟨h, hh, hhG, hhU, hA₂h⟩ := hGrad.spread hDG (hG0G hA₂i) hA₂.1 hP hA₂P
    obtain ⟨hch, hsp⟩ := hB.away_chart hD hh hhU.2.1
    have hinv : G.IsHomogeneousSubalgebra (away D h) := hGrad.adjoin hDG (by
      rintro x rfl
      obtain ⟨l, hl⟩ := hhG
      exact ⟨-l, G.inv _ _ hl⟩)
    refine ⟨away D h, S₂, hch, hinv, by rw [hsp]; exact ⟨hP, hhU⟩, hS₂f, ⟨hgen.1.trans hA₂h, ?_⟩,
      fun f hf => let ⟨L, hL⟩ := hS₂h f hf; hHom L f hL, f, hf, hS₂0 f hf⟩
    intro P' hP'
    have hP'l : IsLocalSubalgebra P' := (hB.spec_iff.mp hP').1
    obtain ⟨R₄, ⟨hR₄, hd₄⟩, -⟩ := hB.centre hP'l (hA₂h.trans (le_of_mem_spec hP'))
    rw [hI.pull_at hW (hA₂W hR₄) hP'l hd₄, hgen.2 R₄ hR₄]
    exact span_span_of_le hd₄.1
  have hIdl : IsCoherentIdealSheaf (spec D) (pullback W J) := hI.loc fun P hP =>
    let ⟨A', S', h1, _, h3, hf, h4, _, h6⟩ := hloc P hP; ⟨A', S', h1, h3, hf, h4, h6⟩
  have hInv : G.IsHomogeneousIdeal (spec D) (pullback W J) := hI.inv_loc fun P hP =>
    let ⟨A', S', h1, h2, h3, _, h4, h5, _⟩ := hloc P hP; ⟨A', S', h1, h2, h3, h4, h5⟩
  obtain ⟨S, hSf, hgen, hSh, hS0, hSne⟩ := hI.inv_fin hIdl hInv hD hDG subset_rfl
  refine ⟨S, hSf, hgen.1, hSh, hS0, hSne, fun O hO hDO => ?_⟩
  obtain ⟨P, ⟨hP, hdP⟩, -⟩ := hB.centre hO hDO
  obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
  have hPl : IsLocalSubalgebra P := (hB.spec_iff.mp hP).1
  have e1 := hI.pull_at (J := J) hW hR₂ hO (dominates_trans hdP hd₂)
  have e2 := hI.pull_at (J := J) hW hR₂ hPl hd₂
  rw [e1, ← span_span_of_le hdP.1, ← e2, hgen.2 P hP, span_span_of_le hdP.1]
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
