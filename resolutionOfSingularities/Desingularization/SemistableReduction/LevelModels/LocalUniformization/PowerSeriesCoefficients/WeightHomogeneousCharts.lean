import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominationPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowupOnWall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasWeight_inv {i : K →ₐ[k] K'} {μ : K'} {l : ℤ} {f : K'} (h : HasWeight i μ l f) : HasWeight i μ (-l) f⁻¹ := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [map_inv₀, zpow_neg, mul_inv]

theorem isHomogeneous_of_hasWeight {G : TorusGrading vk K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {e : ℤ} {x : K'} (h : HasWeight i μ e x) : IsHomogeneous G x := by
  refine ⟨fun _ => e, ?_⟩
  rw [← SetLike.mem_coe, hpc]
  exact h

theorem isHomogeneousSubalgebra_of_forall_component_hasWeight (hG : GradedSubalgebraProperties vk) {j : ℕ} {GB : TorusGrading vk K' j} {G : TorusGrading vk K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (hComponentHasWeight : ∀ L (x : K'), x ∈ GB.pc L → ∃ e : ℤ, HasWeight i μ e x)
    {A : Subalgebra vk.integer K'} (hA : GB.IsHomogeneousSubalgebra A) : G.IsHomogeneousSubalgebra A := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA hx
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨e, he⟩ := hComponentHasWeight l (c l) (hc l).1
  have h1 : c l ∈ G.pc (fun _ => e) := by
    rw [← SetLike.mem_coe, hpc]
    exact he
  exact Submodule.mem_iSup_of_mem (fun _ => e) ⟨h1, (hc l).2⟩

theorem isWeightInvariant_of_isHomogeneousSubalgebra {G : TorusGrading vk K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {A : Subalgebra vk.integer K'} (hA : G.IsHomogeneousSubalgebra A) : IsWeightInvariant i μ A := by
  intro f hf
  have h1 := hA hf
  refine (iSup_le fun l => ?_ : (⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule A) ≤
    Submodule.span vk.integer {g | g ∈ A ∧ IsWeightHomogeneous i μ g}) h1
  rintro y ⟨hy1, hy2⟩
  refine Submodule.subset_span ⟨hy2, l 0, ?_⟩
  have hy1' : y ∈ (G.pc l : Set K') := hy1
  rw [hpc] at hy1'
  exact hy1'

theorem exists_isAffineChart_le_mem_of_isHomogeneous (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) {j : ℕ} (G : TorusGrading vk K' j) {E₁ R' : Subalgebra vk.integer K'}
    (hE₁ : GlobalPrincipalization.IsAffineChart E₁) (hinv : G.IsHomogeneousSubalgebra E₁) (hR' : R' ∈ spec E₁) {x : K'} (hx : x ∈ R') (hhx : IsHomogeneous G x) :
    ∃ E₂, GlobalPrincipalization.IsAffineChart E₂ ∧ G.IsHomogeneousSubalgebra E₂ ∧ R' ∈ spec E₂ ∧ E₁ ≤ E₂ ∧ x ∈ E₂ := by
  have hx1 : x ∈ span R' {1} := Submodule.mem_span_singleton.2 ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩
  have h1 : ∀ f ∈ ({1} : Set K'), IsHomogeneous G f := by
    rintro f rfl
    exact ⟨0, G.one⟩
  obtain ⟨h, hhE, hhH, hhU, hhx'⟩ := hG.denom hinv hR' h1 hhx hx1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hhx'
  have hhxE : h * x ∈ E₁ := by
    rw [← ha]
    simp [Subalgebra.smul_def]
  have h0 : h ≠ 0 := hhU.2.1
  obtain ⟨hc, hsp⟩ := hB.away_chart hE₁ hhE h0
  refine ⟨away E₁ h, hc, ?_, ?_, ?_, ?_⟩
  · refine hG.adjoin (S := {h⁻¹}) hinv ?_
    rintro f rfl
    obtain ⟨l, hl⟩ := hhH
    exact ⟨-l, G.inv l h hl⟩
  · rw [hsp]
    exact ⟨hR', hhU⟩
  · intro y hy
    exact Algebra.subset_adjoin (Or.inl hy)
  · exact (hB.mem_away hhE h0).2 ⟨1, by rw [pow_one]; exact hhxE⟩

theorem exists_isAffineChart_le_forall_mem_list_of_isHomogeneous (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) {j : ℕ} (G : TorusGrading vk K' j) {R' : Subalgebra vk.integer K'} :
    ∀ (L : List K') (E₁ : Subalgebra vk.integer K'), GlobalPrincipalization.IsAffineChart E₁ → G.IsHomogeneousSubalgebra E₁ → R' ∈ spec E₁ →
      (∀ x ∈ L, x ∈ R' ∧ IsHomogeneous G x) →
      ∃ E₂, GlobalPrincipalization.IsAffineChart E₂ ∧ G.IsHomogeneousSubalgebra E₂ ∧ R' ∈ spec E₂ ∧ E₁ ≤ E₂ ∧ ∀ x ∈ L, x ∈ E₂
  | [], E₁, hc, hi, hR, _ => ⟨E₁, hc, hi, hR, le_rfl, by simp⟩
  | x :: L, E₁, hc, hi, hR, hL => by
    obtain ⟨E₂, hc2, hi2, hR2, hle2, hx2⟩ :=
      exists_isAffineChart_le_mem_of_isHomogeneous hB hG G hc hi hR (hL x List.mem_cons_self).1 (hL x List.mem_cons_self).2
    obtain ⟨E₃, hc3, hi3, hChartRegular, hle3, hx3⟩ :=
      exists_isAffineChart_le_forall_mem_list_of_isHomogeneous hB hG G L E₂ hc2 hi2 hR2 (fun y hy => hL y (List.mem_cons_of_mem x hy))
    refine ⟨E₃, hc3, hi3, hChartRegular, hle2.trans hle3, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hle3 hx2
    · exact hx3 y hy

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowupOnWall
