import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousPrincipalChart
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem isAffineChart_and_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) :
    GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A₀ g v N) ∧
    spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ monomialCube i F.X F.π v N ∧ ∃ R ∈ spec A₀, Dominates R' (R.map i)} ∧
    ∀ {j' : ℕ} (G' : TorusGrading k K' j'), (∀ f, IsHomogeneous F.G f → IsHomogeneous G' (i f)) → (∀ a, IsHomogeneous G' (v a)) →
      G'.IsGradedSubalgebra (cubeChartOfGenerator i A₀ g v N) := by
  obtain ⟨hc, hs, hinv⟩ :=
    hCh i ι v N F.X F.π A₀ g hQ F.var F.idl hg.chart hg.sub hg.mem hg.ne hg.gen
  refine ⟨hc, hs, ?_⟩
  intro j' G' hi hv
  exact hinv F.G G' hg.inv hg.hom hi hv

theorem spec_cubeChartOfGenerator_subset (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) :
    spec (cubeChartOfGenerator i A₀ g v N) ⊆ monomialCube i F.X F.π v N := by
  rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1]
  intro _ h
  exact h.1

theorem mem_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g)
    {R' : Subalgebra k K'} (hR' : R' ∈ monomialCube i F.X F.π v N) {R : Subalgebra k K} (hR : R ∈ spec A₀)
    (hd : Dominates R' (R.map i)) : R' ∈ spec (cubeChartOfGenerator i A₀ g v N) := by
  rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1]
  exact ⟨hR', R, hR, hd⟩

theorem exists_mem_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {s : Set (Subalgebra k K × K)}
    (hs : ∀ p ∈ s, HomogeneousPrincipalChart F p.1 p.2) (hcov : ∀ R ∈ F.X, ∃ p ∈ s, R ∈ spec p.1) {R' : Subalgebra k K'}
    (hR' : R' ∈ monomialCube i F.X F.π v N) : ∃ p ∈ s, R' ∈ spec (cubeChartOfGenerator i p.1 p.2 v N) := by
  obtain ⟨R, hR, hd, -⟩ := id hR'
  obtain ⟨p, hp, hRp⟩ := hcov R hR
  exact ⟨p, hp, mem_spec_cubeChartOfGenerator hCh hQ (hs p hp) hR' hRp hd⟩

theorem isNormalSeparatedVariety_monomialCube (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) (hCh : CubeChartsOverChart k)
    (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F) : IsNormalSeparatedVariety (monomialCube i F.X F.π v N) := by
  obtain ⟨s, hsf, hsne, hgp, hcov⟩ := exists_finite_homogeneousPrincipalChart_cover hB hI hG hV F hP
  refine ⟨⟨(fun p => cubeChartOfGenerator i p.1 p.2 v N) '' s, hsf.image _, hsne.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro hR'
      obtain ⟨p, hp, h⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
      exact ⟨_, ⟨p, hp, rfl⟩, h⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
      exact spec_cubeChartOfGenerator_subset hCh hQ (hgp p hp) h
  · intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
    obtain ⟨S₁, hS₁, hdd₁, -⟩ := id h₁
    obtain ⟨S₂, hS₂, hdd₂, -⟩ := id h₂
    have e : S₁ = S₂ := F.var.2 S₁ hS₁ S₂ hS₂ (O.comap i) (mem_comap_or_inv_mem_comap i hO)
      (dominates_comap_of_dominates_of_dominates_map i hd₁ hdd₁) (dominates_comap_of_dominates_of_dominates_map i hd₂ hdd₂)
    subst e
    obtain ⟨p, hp, hRp⟩ := hcov S₁ hS₁
    have m1 := mem_spec_cubeChartOfGenerator hCh hQ (hgp p hp) h₁ hRp hdd₁
    have m2 := mem_spec_cubeChartOfGenerator hCh hQ (hgp p hp) h₂ hRp hdd₂
    have hloc : IsLocalSubalgebra O := (hB.val hO).1
    obtain ⟨R, -, huniq⟩ := hB.centre hloc ((le_of_mem_spec hB m1).trans hd₁.1)
    exact (huniq R₁ ⟨m1, hd₁⟩).trans (huniq R₂ ⟨m2, hd₂⟩).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
