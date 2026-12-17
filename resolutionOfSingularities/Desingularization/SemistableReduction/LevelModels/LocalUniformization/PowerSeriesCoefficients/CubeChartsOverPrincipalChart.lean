import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeChartAffine
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace CubeChartsOverPrincipalChart
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem isHomogeneousSubalgebra_bot {j : ℕ} (G : TorusGrading vk K' j) : G.IsHomogeneousSubalgebra (⊥ : Subalgebra vk.integer K') := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra vk.integer K') := hx
  rw [Algebra.mem_bot] at hx'
  obtain ⟨c, rfl⟩ := hx'
  apply le_iSup (fun l => (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule (⊥ : Subalgebra vk.integer K')) 0
  refine ⟨?_, hx⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (G.pc 0).smul_mem c G.one

theorem isHomogeneous_pow {j : ℕ} (G : TorusGrading vk K' j) {x : K'} (h : IsHomogeneous G x) (n : ℕ) : IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero]; exact G.one⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := h
    exact ⟨l + m, by rw [pow_succ]; exact G.mul _ _ _ _ hl hm⟩

theorem isHomogeneous_div {j : ℕ} (G : TorusGrading vk K' j) {x y : K'} (hx : IsHomogeneous G x) (hy : IsHomogeneous G y) : IsHomogeneous G (x / y) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨l + -m, by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hm)⟩

theorem isHomogeneousSubalgebra_cubeChartOfGenerator (hGr : GradedSubalgebraProperties vk) (hNI : NormalizationGradingInvariant vk) [Finite ι] (i : K →ₐ[k] K')
    (v : ι → K') (N : ι → ℕ) (A₀ : Subalgebra vk.integer K) (g : K) (hQ : IsCubeVariables i v N) (hA : GlobalPrincipalization.IsAffineChart A₀)
    {j j' : ℕ} (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (hGA : G.IsHomogeneousSubalgebra A₀) (hg : IsHomogeneous G g)
    (hi : ∀ f, IsHomogeneous G f → IsHomogeneous G' (i f)) (hv : ∀ a, IsHomogeneous G' (v a)) : G'.IsHomogeneousSubalgebra (cubeChartOfGenerator i A₀ g v N) := by
  obtain ⟨T, -, hTh, hT⟩ := hGr.gens hGA hA.1
  have hBeq := adjoinCubeCoordinates_eq_adjoin i A₀ g v N T hT.symm
  have hInvB : G'.IsHomogeneousSubalgebra (adjoinCubeCoordinates i A₀ g v N) := by
    have h1 := hGr.adjoin (A := (⊥ : Subalgebra vk.integer K'))
      (S := i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) (isHomogeneousSubalgebra_bot G') (by
        rintro f ((⟨t, ht, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        · exact hi t (hTh t ht)
        · exact hv a
        · exact isHomogeneous_div G' (isHomogeneous_pow G' (hi g hg) _) (hv a))
    have e : Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer K') : Set K') ∪
        (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))) =
        Algebra.adjoin vk.integer (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro x (hx | hx)
        · have hx' : x ∈ (⊥ : Subalgebra vk.integer K') := hx
          rw [Algebra.mem_bot] at hx'
          obtain ⟨c, rfl⟩ := hx'
          exact Subalgebra.algebraMap_mem _ c
        · exact Algebra.subset_adjoin hx
      · exact Algebra.adjoin_mono Set.subset_union_right
    rw [hBeq, ← e]
    exact h1
  exact hNI hInvB (adjoinCubeCoordinates_fg i A₀ g v N hA.1) (isFractionSubalgebra_adjoinCubeCoordinates i A₀ g v N hQ hA.2.1)

end CubeChartsOverPrincipalChart

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeChartsOverPrincipalChart in
theorem cubeChartsOverPrincipalChart (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hGr : GradedSubalgebraProperties vk) (hNF : NormalizationFinite vk)
    (hNI : NormalizationGradingInvariant vk) : CubeChartsOverPrincipalChart vk := by
  intro K K' _ _ _ _ i ι _ v N X π A₀ g hQ hX _ hA hAX _ _ hπ
  exact ⟨isAffineChart_cubeChartOfGenerator hNF i A₀ g v N hQ hA, spec_cubeChartOfGenerator hB hV hNF i v N X π A₀ g hQ hX hA hAX hπ,
    fun G G' hGA hg hi hv => isHomogeneousSubalgebra_cubeChartOfGenerator hGr hNI i v N A₀ g hQ hA G G' hGA hg hi hv⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
