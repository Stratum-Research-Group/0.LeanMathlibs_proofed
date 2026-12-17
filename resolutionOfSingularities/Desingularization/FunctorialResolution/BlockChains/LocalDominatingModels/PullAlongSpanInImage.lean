import Desingularization.SemistableReduction.LocalDominatingModels.PullAlongSpanInImage
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.TaylorRadiusFormula
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLocalSubalgebra_of_mem (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX hR
  exact (L.base.spec_iff.1 hA).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.eq_of_dominates_map_of_mem (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R R₁ : Subalgebra k K}
    (hR : R ∈ X) (hR₁ : R₁ ∈ X) {S : Subalgebra k K'} (hS : BirationalAlgebra.IsLocalSubalgebra S) (h₁ : Desingularization.LogRegularModels.Dominates S (R.map i))
    (h₂ : Desingularization.LogRegularModels.Dominates S (R₁.map i)) : R = R₁ :=
  L.var.dom_eq hX hR hR₁ (isLocalSubalgebra_comap i hS) (dominates_comap_of_dominates_map i h₁) (dominates_comap_of_dominates_map i h₂)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullAlong_eq_spanIn_image (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    {S : Subalgebra k K'} (hS : BirationalAlgebra.IsLocalSubalgebra S) (h : Desingularization.LogRegularModels.Dominates S (R.map i)) (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    pullAlong i X J S = Desingularization.LogRegularModels.spanIn S (i '' J R) := by
  unfold pullAlong
  congr 1
  ext g
  constructor
  · rintro ⟨R₁, hR₁, hd, f, hf, rfl⟩
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.eq_of_dominates_map_of_mem L i hX hR₁ hR hS hd h] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_image (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} {X' : Desingularization.LogRegularModels.Model k K'} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hX' : Desingularization.LogRegularModels.IsNormalVariety X') {R : Subalgebra k K} (hR : R ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ X')
    (hR'd : Desingularization.LogRegularModels.Dominates R' (R.map i)) {S : Subalgebra k K'} (hS : BirationalAlgebra.IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R') (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.LogRegularModels.pullback X' (pullAlong i X J) S = Desingularization.LogRegularModels.spanIn S (i '' J R) := by
  rw [L.idls.pull_at hX' hR' hS hSR', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullAlong_eq_spanIn_image L i hX hR (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLocalSubalgebra_of_mem L hX' hR') hR'd, spanIn_spanIn_of_le hSR'.1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_singleton (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} {X' : Desingularization.LogRegularModels.Model k K'} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hX' : Desingularization.LogRegularModels.IsNormalVariety X') {J : Desingularization.LogRegularModels.IdealSheaf k K} {x R : Subalgebra k K} {g : K} (hR : R ∈ X) (hx : BirationalAlgebra.IsLocalSubalgebra x)
    (hxR : Desingularization.LogRegularModels.Dominates x R) (hg : Desingularization.LogRegularModels.pullback X J x = Desingularization.LogRegularModels.spanIn x {g}) {S R' : Subalgebra k K'} {R₁ : Subalgebra k K}
    (hR₁ : R₁ ∈ X) (hR' : R' ∈ X') (hR'd : Desingularization.LogRegularModels.Dominates R' (R₁.map i)) (hS : BirationalAlgebra.IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R')
    (hSx : Desingularization.LogRegularModels.Dominates S (x.map i)) : Desingularization.LogRegularModels.pullback X' (pullAlong i X J) S = Desingularization.LogRegularModels.spanIn S {i g} := by
  have e : R₁ = R := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.eq_of_dominates_map_of_mem L i hX hR₁ hR hS (dominates_trans hSR' hR'd) (dominates_trans hSx (dominates_map i hxR))
  subst e
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_image L i hX hX' hR₁ hR' hR'd hS hSR']
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hJ : Desingularization.LogRegularModels.pullback X J x = Desingularization.LogRegularModels.spanIn x (J R₁) := L.idls.pull_at hX hR₁ hx hxR
  apply spanIn_eq_spanIn_singleton
  · rintro _ ⟨f, hf, rfl⟩
    have : f ∈ Desingularization.LogRegularModels.spanIn x {g} := by rw [← hg, hJ]; exact Submodule.subset_span hf
    have := map_mem_spanIn_image i hxS this
    simpa using this
  · have : g ∈ Desingularization.LogRegularModels.spanIn x (J R₁) := by rw [← hJ, hg]; exact Submodule.subset_span rfl
    exact map_mem_spanIn_image i hxS this
end

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
