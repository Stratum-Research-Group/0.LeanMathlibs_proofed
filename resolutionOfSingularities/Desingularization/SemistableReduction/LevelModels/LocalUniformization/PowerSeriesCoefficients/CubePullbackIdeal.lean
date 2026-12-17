import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeModelSpace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InvariantPrincipalCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem exists_unique_dominated_pullbackIdeal_eq (hCen : CubePointLiesOverUniquePoint vk) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealIsPrincipal F) {R' : Subalgebra vk.integer K'}
    (hR' : R' ∈ cubeModelSpace i F.X F.π v N) :
    ∃ R ∈ F.X, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ (∀ R₁ ∈ F.X, Dominates R' (R₁.map (i.restrictScalars vk.integer)) → R₁ = R) ∧
      ∀ J : IdealSheaf vk K, pullbackIdeal i F.X J R' = span R' (i '' J R) := by
  obtain ⟨R, hR, hd, -, hu, -, -, hpull, -⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
  exact ⟨R, hR, hd, hu, hpull⟩

theorem isGeneratedOn_cubeChartOfGenerator_pullbackIdeal (hCen : CubePointLiesOverUniquePoint vk) (hCh : CubeChartsOverPrincipalChart vk) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealIsPrincipal F)
    {A₀ : Subalgebra vk.integer K} {g : K} (hg : IsInvariantPrincipalChart F A₀ g) {J : IdealSheaf vk K} {S : Set K} (hJ : IsGeneratedOn A₀ J S) :
    IsGeneratedOn (cubeChartOfGenerator i A₀ g v N) (pullbackIdeal i F.X J) (i '' S) := by
  refine ⟨?_, fun R'' hR'' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl ((Subalgebra.mem_map).2 ⟨s, hJ.1 hs, rfl⟩))))
  · have hmc := spec_cubeChartOfGenerator_subset hCh hQ hg hR''
    rw [(isAffineChart_cubeChartOfGenerator_and_spec_eq hCh hQ hg).2.1] at hR''
    obtain ⟨-, R, hRA, hd⟩ := hR''
    obtain ⟨R1, hR1, hd1, hu, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hmc
    have e : R = R1 := hu R (hg.sub hRA) hd
    subst e
    rw [hpull, hJ.2 R hRA, span_image_span i hd.1]

theorem idealSheaf_subset (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} {π : IdealSheaf vk K} (hX : IsSeparatedVariety X) (hπ : IsCoherentIdealSheaf X π)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InvariantPrincipalCharts
