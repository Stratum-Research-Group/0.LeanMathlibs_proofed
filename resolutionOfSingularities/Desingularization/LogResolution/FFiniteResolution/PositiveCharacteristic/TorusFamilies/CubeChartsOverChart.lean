import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartOfGeneratorAffine
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace CubeChartsOverChart
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem isGradedSubalgebra_bot {j : ℕ} (G : TorusGrading k K' j) : G.IsGradedSubalgebra (⊥ : Subalgebra k K') := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k K') := hx
  rw [Algebra.mem_bot] at hx'
  obtain ⟨c, rfl⟩ := hx'
  apply le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule (⊥ : Subalgebra k K')) 0
  refine ⟨?_, hx⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (G.pc 0).smul_mem c G.one

theorem isHomogeneous_pow {j : ℕ} (G : TorusGrading k K' j) {x : K'} (h : IsHomogeneous G x) (n : ℕ) : IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero]; exact G.one⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := h
    exact ⟨l + m, by rw [pow_succ]; exact G.mul _ _ _ _ hl hm⟩

theorem isHomogeneous_div {j : ℕ} (G : TorusGrading k K' j) {x y : K'} (hx : IsHomogeneous G x) (hy : IsHomogeneous G y) : IsHomogeneous G (x / y) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨l + -m, by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hm)⟩

theorem cubeChartOfGenerator_isInvariant (hGr : GradedSubalgebraProperties k) (hNI : NormalizationInvariant k) [Finite ι] (i : K →ₐ[k] K')
    (v : ι → K') (N : ι → ℕ) (A₀ : Subalgebra k K) (g : K) (hQ : IsCubeVariables i v N) (hA : GlobalPresentations.IsAffineChart A₀)
    {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j') (hGA : G.IsGradedSubalgebra A₀) (hg : IsHomogeneous G g)
    (hi : ∀ f, IsHomogeneous G f → IsHomogeneous G' (i f)) (hv : ∀ a, IsHomogeneous G' (v a)) : G'.IsGradedSubalgebra (cubeChartOfGenerator i A₀ g v N) := by
  obtain ⟨T, -, hTh, hT⟩ := hGr.gens hGA hA.1
  have hBeq := adjoinChartAlgebra_eq_adjoin i A₀ g v N T hT.symm
  have hInvB : G'.IsGradedSubalgebra (adjoinChartAlgebra i A₀ g v N) := by
    have h1 := hGr.adjoin (A := (⊥ : Subalgebra k K'))
      (S := i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) (isGradedSubalgebra_bot G') (by
        rintro f ((⟨t, ht, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        · exact hi t (hTh t ht)
        · exact hv a
        · exact isHomogeneous_div G' (isHomogeneous_pow G' (hi g hg) _) (hv a))
    have e : Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪
        (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))) =
        Algebra.adjoin k (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro x (hx | hx)
        · have hx' : x ∈ (⊥ : Subalgebra k K') := hx
          rw [Algebra.mem_bot] at hx'
          obtain ⟨c, rfl⟩ := hx'
          exact Subalgebra.algebraMap_mem _ c
        · exact Algebra.subset_adjoin hx
      · exact Algebra.adjoin_mono Set.subset_union_right
    rw [hBeq, ← e]
    exact h1
  exact hNI hInvB (adjoinChartAlgebra_fg i A₀ g v N hA.1) (isFractionSubalgebra_adjoinChartAlgebra i A₀ g v N hQ hA.2.1)

end CubeChartsOverChart

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart in
theorem cubeChartsOverChart_of_normalizationFinite (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k)
    (hNI : NormalizationInvariant k) : CubeChartsOverChart k := by
  intro K K' _ _ _ _ i ι _ v N X π A₀ g hQ hX _ hA hAX _ _ hπ
  exact ⟨isAffineChart_cubeChartOfGenerator hNF i A₀ g v N hQ hA, spec_cubeChartOfGenerator hB hV hNF i v N X π A₀ g hQ hX hA hAX hπ,
    fun G G' hGA hg hi hv => cubeChartOfGenerator_isInvariant hGr hNI i v N A₀ g hQ hA G G' hGA hg hi hv⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
