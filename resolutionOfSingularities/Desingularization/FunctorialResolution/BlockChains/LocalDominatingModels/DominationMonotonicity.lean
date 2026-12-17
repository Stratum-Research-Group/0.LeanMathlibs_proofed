import Desingularization.SemistableReduction.LocalDominatingModels.DominationMonotonicity
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.BallCoeffsIndependentOfNeighborhood
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundTransportsToOverlap
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

end

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.isLocalSubalgebra_of_mem_of_isNormalVariety (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 hRA).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.pullback_apply_of_mem (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.pullback W J R = Desingularization.LogRegularModels.spanIn R (J R) := by
  have hloc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.isLocalSubalgebra_of_mem_of_isNormalVariety L hW hR
  have hs : {f | ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates R R₀ ∧ f ∈ J R₀} = J R := by
    ext f
    constructor
    · rintro ⟨R₀, hR₀, hd, hf⟩
      have hEq : R = R₀ := L.var.dom_eq hW hR hR₀ hloc ⟨le_rfl, subset_rfl⟩ hd
      rwa [hEq]
    · intro hf
      exact ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩
  unfold Desingularization.LogRegularModels.pullback
  rw [hs]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.isOpenSubspace_setOf_mem_inter_dominates_map (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {X X' W' : Desingularization.LogRegularModels.Model k K'} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hX' : Desingularization.LogRegularModels.IsOpenSubspace X' W') {V W : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsOpenSubspace V W) :
    Desingularization.LogRegularModels.IsOpenSubspace {z | z ∈ X ∧ z ∈ X' ∧ ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i)} X := by
  refine ⟨fun z hz => hz.1, ?_⟩
  rintro z ⟨hzX, hzX', y, hyV, hd⟩
  obtain ⟨Ay, hAy, hyA, hAyV⟩ := hV.2 y hyV
  have hU := (L.var.above hX (hAy.1.map i)).1
  have hUX' := L.var.inter hU hX'
  have hle : Ay.map i ≤ z :=
    (Subalgebra.map_mono (L.base.spec_iff.1 hyA).2.1).trans hd.1
  obtain ⟨A', hA', hzA', hA'sub⟩ := hUX'.2 z ⟨⟨hzX, hle⟩, hzX'⟩
  refine ⟨A', hA', hzA', fun R hR => ?_⟩
  obtain ⟨⟨hRX, hRle⟩, hRX'⟩ := hA'sub hR
  refine ⟨hRX, hRX', ?_⟩
  have hloc := BallPresentationCoeffsIndependent.isLocalSubalgebra_comap i (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.isLocalSubalgebra_of_mem_of_isNormalVariety L hX hRX)
  have hle' : Ay ≤ R.comap i := fun x hx => hRle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨y', ⟨hy'A, hdom⟩, -⟩ := L.base.centre hloc hle'
  exact ⟨y', hAyV hy'A, BallPresentationCoeffsIndependent.dominates_map_of_dominates_comap i hdom⟩

end Desingularization.SemistableReduction.Cubes.RoundTransportsToOverlap
