import Desingularization.SemistableReduction.SeriesFamilies.CubeChartCover
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem exists_dominated_unique_pullAlong_eq (hCen : CubePointLiesOverUniquePoint k) (hQ : IsCubeVariables i v N) (hP : IsPrincipalUniformizer F) {R' : Subalgebra k K'}
    (hR' : R' ∈ cubeExtensionSpace i F.X F.π v N) :
    ∃ R ∈ F.X, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ (∀ R₁ ∈ F.X, Desingularization.LogRegularModels.Dominates R' (R₁.map i) → R₁ = R) ∧
      ∀ J : Desingularization.LogRegularModels.IdealSheaf k K, pullAlong i F.X J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R) := by
  obtain ⟨R, hR, hd, -, hu, -, -, hpull, -⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
  exact ⟨R, hR, hd, hu, hpull⟩

theorem isGeneratedOn_cubeChartOfGenerator_pullAlong (hCen : CubePointLiesOverUniquePoint k) (hCh : CubeChartsOverPrincipalChart k) (hQ : IsCubeVariables i v N) (hP : IsPrincipalUniformizer F)
    {A₀ : Subalgebra k K} {g : K} (hg : IsHomogeneousPrincipalChart F A₀ g) {J : Desingularization.LogRegularModels.IdealSheaf k K} {S : Set K} (hJ : IsGeneratedOn A₀ J S) :
    IsGeneratedOn (cubeChartOfGenerator i A₀ g v N) (pullAlong i F.X J) (i '' S) := by
  refine ⟨?_, fun R'' hR'' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact le_normalize _ (Algebra.subset_adjoin (Or.inl (Or.inl ((Subalgebra.mem_map).2 ⟨s, hJ.1 hs, rfl⟩))))
  · have hmc := spec_cubeChartOfGenerator_subset hCh hQ hg hR''
    rw [(cubeChartOfGenerator_isChart_spec_eq hCh hQ hg).2.1] at hR''
    obtain ⟨-, R, hRA, hd⟩ := hR''
    obtain ⟨R1, hR1, hd1, hu, hpull⟩ := exists_dominated_unique_pullAlong_eq hCen hQ hP hmc
    have e : R = R1 := hu R (hg.sub hRA) hd
    subst e
    rw [hpull, hJ.2 R hRA, spanIn_image_spanIn i hd.1]

theorem ideal_apply_subset_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π)
    {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

end Desingularization.SemistableReduction.BallFamilies.HomogeneousPrincipalCharts
