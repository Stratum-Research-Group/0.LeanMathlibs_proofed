import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InvariantPrincipalChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

theorem le_normalization {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (A' : Subalgebra vk.integer K) :
    A' ≤ GlobalPrincipalization.normalization A' := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A' x
  have h := isIntegral_algebraMap (R := A') (A := K) (x := ⟨x, hx⟩)
  simpa using h

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_finset_isInvariantPrincipalChart_cover (L : AlgebraicLemmas vk) (A : LocalizedFrame vk) : ∃ s : Finset (Subalgebra vk.integer A.K × A.K),
    (∀ c ∈ s, IsInvariantPrincipalChart A c.1 c.2) ∧ ∀ R ∈ A.variety, ∃ c ∈ s, R ∈ spec c.1 := by
  classical
  have hch : ∀ x : {R // R ∈ A.variety}, ∃ baseChart g, IsInvariantPrincipalChart A baseChart g ∧ x.1 ∈ spec baseChart :=
    fun x => exists_isInvariantPrincipalChart_mem_spec L A x.2
  choose A0f gf hA0f hxf using hch
  obtain ⟨s, hsf, hs⟩ := L.var.subcover (fun x => spec (A0f x)) A.F.var
    (fun x => ⟨(hA0f x).sub, fun R hR => ⟨A0f x, (hA0f x).chart, hR, subset_rfl⟩⟩)
  refine ⟨hsf.toFinset.image (fun x => (A0f x, gf x)), ?_, ?_⟩
  · intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact hA0f x
  · intro R hR
    have h1 : R ∈ ⋃ x, spec (A0f x) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hxf ⟨R, hR⟩⟩
    rw [hs] at h1
    obtain ⟨x, hx, hRx⟩ := Set.mem_iUnion₂.1 h1
    exact ⟨(A0f x, gf x), Finset.mem_image.2 ⟨x, (Set.Finite.mem_toFinset hsf).2 hx, rfl⟩, hRx⟩

variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem isHomogeneous_map (hc : IsCube A B i v N) {f : A.K} (hf : CommutativeAlgebra.IsHomogeneous A.F.G f) : CommutativeAlgebra.IsHomogeneous B.F.G (i f) := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨l, hl⟩ := hf
  have h := hσ l 0 f hl
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at h
  exact ⟨_, h⟩

theorem isHomogeneous_coordinate (hc : IsCube A B i v N) (a : ι) : CommutativeAlgebra.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  have h := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have e : i 1 * ∏ t, v t ^ (Pi.single a (1 : ℤ) : ι → ℤ) t = v a := by
    rw [map_one, one_mul, Finset.prod_eq_single a]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · intro h'
      exact absurd (Finset.mem_univ a) h'
  rw [e] at h
  exact ⟨_, h⟩

theorem cubeChartOfGenerator_isAffineChart_and_dominates (L : AlgebraicLemmas vk) (hCubeChartsOverPrincipal : BallFamilies.CubeChartsOverPrincipalChart vk) (hc : IsCube A B i v N) {baseChart : Subalgebra vk.integer A.K} {g : A.K}
    (hA : IsInvariantPrincipalChart A baseChart g) :
    GlobalPrincipalization.IsAffineChart (BallFamilies.cubeChartOfGenerator i baseChart g v N) ∧ spec (BallFamilies.cubeChartOfGenerator i baseChart g v N) ⊆ B.variety ∧ B.F.G.IsHomogeneousSubalgebra (BallFamilies.cubeChartOfGenerator i baseChart g v N) ∧
    (∀ R' ∈ spec (BallFamilies.cubeChartOfGenerator i baseChart g v N), baseChart.map (i.restrictScalars vk.integer) ≤ R') ∧
    ∀ R' ∈ B.variety, baseChart.map (i.restrictScalars vk.integer) ≤ R' → R' ∈ spec (BallFamilies.cubeChartOfGenerator i baseChart g v N) ∧ ∃ R ∈ spec baseChart, Dominates R' (R.map (i.restrictScalars vk.integer)) := by
  have hq : BallFamilies.IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨hCc, hCs, hCi⟩ := hCubeChartsOverPrincipal i ι v N A.F.X A.F.π baseChart g hq A.F.var A.F.idl hA.chart hA.sub hA.gmem hA.g0 hA.pi
  have hAC : baseChart.map (i.restrictScalars vk.integer) ≤ BallFamilies.cubeChartOfGenerator i baseChart g v N := by
    intro x hx
    apply le_normalization
    exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
  refine ⟨hCc, ?_, hCi A.F.G B.F.G hA.inv hA.hom (fun f hf => isHomogeneous_map hc hf) (fun a => isHomogeneous_coordinate hc a), ?_, ?_⟩
  · rw [hCs]
    intro R' hR'
    change R' ∈ B.F.X
    rw [hc.X_eq]
    exact hR'.1
  · intro R' hR'
    exact hAC.trans (le_of_mem_spec L hR')
  · intro R' hR' hle
    obtain ⟨R2, hR2, hd2⟩ := exists_dominates_map_of_isCube hc hR'
    have hl := isLocalSubalgebra_of_mem L B.F.var hR'
    have hS := isLocalSubalgebra_comap i hl
    have hA0S : baseChart ≤ R'.comap (i.restrictScalars vk.integer) := fun x hx => hle ⟨x, hx, rfl⟩
    obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS hA0S
    have e := L.var.dom_eq A.F.var hR2 (hA.sub hCentreMem) hS (dominates_comap_of_dominates_map i hd2) hd3
    subst e
    refine ⟨?_, R2, hCentreMem, hd2⟩
    rw [hCs]
    refine ⟨?_, R2, hCentreMem, hd2⟩
    have hB : R' ∈ B.F.X := hR'
    rwa [hc.X_eq] at hB
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
