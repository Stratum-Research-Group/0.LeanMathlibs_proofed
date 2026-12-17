import Desingularization.SemistableReduction.PolydiscInvariance.InvariantPrincipalChartCover
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.InvariantPrincipalCharts
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_finite_isInvariantPrincipalChart_cover (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : ∃ s : Finset (Subalgebra k A.K × A.K),
    (∀ c ∈ s, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.IsInvariantPrincipalChart A c.1 c.2) ∧ ∀ R ∈ A.space, ∃ c ∈ s, R ∈ Desingularization.LogRegularModels.spec c.1 := by
  classical
  have hch : ∀ x : {R // R ∈ A.space}, ∃ chart g, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.IsInvariantPrincipalChart A chart g ∧ x.1 ∈ Desingularization.LogRegularModels.spec chart :=
    fun x => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_isInvariantPrincipalChart_mem_spec L A x.2
  choose A0f gf hA0f hxf using hch
  obtain ⟨s, hsf, hs⟩ := L.var.subcover (fun x => Desingularization.LogRegularModels.spec (A0f x)) A.F.var
    (fun x => ⟨(hA0f x).sub, fun R hR => ⟨A0f x, (hA0f x).chart, hR, subset_rfl⟩⟩)
  refine ⟨hsf.toFinset.image (fun x => (A0f x, gf x)), ?_, ?_⟩
  · intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact hA0f x
  · intro R hR
    have h1 : R ∈ ⋃ x, Desingularization.LogRegularModels.spec (A0f x) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hxf ⟨R, hR⟩⟩
    rw [hs] at h1
    obtain ⟨x, hx, hRx⟩ := Set.mem_iUnion₂.1 h1
    exact ⟨(A0f x, gf x), Finset.mem_image.2 ⟨x, (Set.Finite.mem_toFinset hsf).2 hx, rfl⟩, hRx⟩

variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isHomogeneous_map_of_isHomogeneous (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {f : A.K} (hf : BirationalAlgebra.IsHomogeneous A.F.G f) : BirationalAlgebra.IsHomogeneous B.F.G (i f) := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨l, hl⟩ := hf
  have := hσ l 0 f hl
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
  exact ⟨_, this⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isHomogeneous_cubeCoordinate (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (a : ι) : BirationalAlgebra.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  have := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have e : i 1 * ∏ t, v t ^ (Pi.single a (1 : ℤ) : ι → ℤ) t = v a := by
    rw [map_one, one_mul, Finset.prod_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [e] at this
  exact ⟨_, this⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isAffineChart_cubeChartOfGenerator (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hCubeChartsOverPrincipalChart : BallFamilies.CubeChartsOverPrincipalChart k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {chart : Subalgebra k A.K} {g : A.K}
    (hA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.IsInvariantPrincipalChart A chart g) :
    Desingularization.LogRegularModels.IsAffineChart (BallFamilies.cubeChartOfGenerator i chart g v N) ∧ Desingularization.LogRegularModels.spec (BallFamilies.cubeChartOfGenerator i chart g v N) ⊆ B.space ∧ B.F.G.IsInvariant (BallFamilies.cubeChartOfGenerator i chart g v N) ∧
    (∀ R' ∈ Desingularization.LogRegularModels.spec (BallFamilies.cubeChartOfGenerator i chart g v N), chart.map i ≤ R') ∧
    ∀ R' ∈ B.space, chart.map i ≤ R' → R' ∈ Desingularization.LogRegularModels.spec (BallFamilies.cubeChartOfGenerator i chart g v N) ∧ ∃ R ∈ Desingularization.LogRegularModels.spec chart, Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  have hq : BallFamilies.IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨hCc, hCs, hCi⟩ := hCubeChartsOverPrincipalChart i ι v N A.F.X A.F.π chart g hq A.F.var A.F.idl hA.chart hA.sub hA.gmem hA.g0 hA.pi
  have hAC : chart.map i ≤ BallFamilies.cubeChartOfGenerator i chart g v N := by
    intro x hx
    apply le_normalization
    exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
  refine ⟨hCc, ?_, hCi A.F.G B.F.G hA.inv hA.hom (fun f hf => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isHomogeneous_map_of_isHomogeneous hc hf) (fun a => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isHomogeneous_cubeCoordinate hc a), ?_, ?_⟩
  · rw [hCs]; intro R' hR'; change R' ∈ B.F.X; rw [hc.X_eq]; exact hR'.1
  · intro R' hR'; exact hAC.trans (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hR')
  · intro R' hR' hle
    obtain ⟨R2, hR2, hd2⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_dominates_map_of_isCube hc hR'
    have hl := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isLocalSubalgebra_of_mem L B.F.var hR'
    have hS := isLocalSubalgebra_comap i hl
    have hA0S : chart ≤ R'.comap i := fun x hx => hle ⟨x, hx, rfl⟩
    obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS hA0S
    have e := L.var.dom_eq A.F.var hR2 (hA.sub hCentreMem) hS (dominates_comap i hd2) hd3
    subst e
    refine ⟨?_, R2, hCentreMem, hd2⟩
    rw [hCs]
    refine ⟨?_, R2, hCentreMem, hd2⟩
    have : R' ∈ B.F.X := hR'
    rwa [hc.X_eq] at this
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
