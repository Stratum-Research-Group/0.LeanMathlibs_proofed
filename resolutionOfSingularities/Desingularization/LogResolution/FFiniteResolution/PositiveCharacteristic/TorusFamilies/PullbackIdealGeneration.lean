import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialCubeNormalSeparated
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem exists_unique_dominated_pullbackIdeal_eq (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F) {R' : Subalgebra k K'}
    (hR' : R' ∈ monomialCube i F.X F.π v N) :
    ∃ R ∈ F.X, Dominates R' (R.map i) ∧ (∀ R₁ ∈ F.X, Dominates R' (R₁.map i) → R₁ = R) ∧
      ∀ J : IdealSheaf k K, pullbackIdeal i F.X J R' = spanIn R' (i '' J R) := by
  obtain ⟨R, hR, hd, -, hu, -, -, hpull, -⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
  exact ⟨R, hR, hd, hu, hpull⟩

theorem isGeneratedOn_pullbackIdeal (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F)
    {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) {J : IdealSheaf k K} {S : Set K} (hJ : IsGeneratedOn A₀ J S) :
    IsGeneratedOn (cubeChartOfGenerator i A₀ g v N) (pullbackIdeal i F.X J) (i '' S) := by
  refine ⟨?_, fun R'' hR'' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact le_normalization _
      (Algebra.subset_adjoin (Or.inl (Or.inl ((Subalgebra.mem_map).2 ⟨s, hJ.1 hs, rfl⟩))))
  · have hmc := spec_cubeChartOfGenerator_subset hCh hQ hg hR''
    rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1] at hR''
    obtain ⟨-, R, hRA, hd⟩ := hR''
    obtain ⟨R1, hR1, hd1, hu, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hmc
    have e : R = R1 := hu R (hg.sub hRA) hd
    subst e
    rw [hpull, hJ.2 R hRA, spanIn_image_spanIn i hd.1]

theorem idealSheaf_apply_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ : IsCoherentIdeal X π) {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
