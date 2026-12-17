import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.EquivariantNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

lemma weightIdeal_eq_span_hasWeight {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') (μ : K') (l : ℕ) (R : Subalgebra vk.integer K') :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l R = span R {f | f ∈ R ∧ HasWeight i μ (l : ℤ) f} := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal
  congr 1
  ext f
  simp [HasWeight, zpow_natCast]

lemma isHomogeneousSubalgebra_bot {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) :
    G.IsHomogeneousSubalgebra (⊥ : Subalgebra vk.integer K) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c G.one
  · exact (⊥ : Subalgebra vk.integer K).algebraMap_mem c

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isWeightInvariant_of_isHomogeneousSubalgebra {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading vk K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra vk.integer K'} (hE : G.IsHomogeneousSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro f hf
  have h := hE hf
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span vk.integer {g | g ∈ E ∧ IsWeightHomogeneous i μ g})
    h ?_ (zero_mem _) (fun x y hx hy => add_mem hx hy)
  intro l x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  apply Submodule.subset_span
  refine ⟨h2, l 0, ?_⟩
  have h1' : x ∈ (G.pc l : Set K') := h1
  rw [hGpc l] at h1'
  exact h1'

lemma isHomogeneousSubalgebra_of_homogeneous_hasWeight (hGrad : GradedSubalgebraProperties vk) {j : ℕ} (G0 : TorusGrading vk K' j) {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading vk K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    (hGhom : ∀ L (x : K'), x ∈ G0.pc L → ∃ e : ℤ, HasWeight i μ e x) {E : Subalgebra vk.integer K'} (hE : G0.IsHomogeneousSubalgebra E) :
    G.IsHomogeneousSubalgebra E := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hE hx
  refine Submodule.sum_mem _ fun L _ => ?_
  obtain ⟨e, he⟩ := hGhom L (c L) (hc L).1
  have hmem : c L ∈ G.pc (fun _ => e) := by
    rw [← SetLike.mem_coe, hGpc]
    exact he
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => e) (Submodule.mem_inf.mpr ⟨hmem, (hc L).2⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
