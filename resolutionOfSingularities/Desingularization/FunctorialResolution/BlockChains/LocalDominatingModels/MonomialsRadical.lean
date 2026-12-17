import Desingularization.SemistableReduction.LocalDominatingModels.MonomialsRadical
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PullAlongSpanInImage
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_eq_spanIn_singleton_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} {p : K}
    (hR : R ∈ X) (hJ : J R = Desingularization.LogRegularModels.spanIn R {p}) (hS : BirationalAlgebra.IsLocalSubalgebra S) (hSR : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.pullback X J S = Desingularization.LogRegularModels.spanIn S {p} := by
  rw [L.idls.pull_at hX hR hS hSR, hJ, spanIn_spanIn_of_le hSR.1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_monomials_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R₀ R S : Subalgebra k K} {p m : K}
    (hR₀ : R₀ ∈ X) (hπ : π R₀ = Desingularization.LogRegularModels.spanIn R₀ {p}) (hR : BirationalAlgebra.IsLocalSubalgebra R) (hRR₀ : Desingularization.LogRegularModels.Dominates R R₀) (hS : BirationalAlgebra.IsLocalSubalgebra S)
    (hSR : Desingularization.LogRegularModels.Dominates S R) (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π) R) : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π) S := by
  have hpR : p ∈ Desingularization.LogRegularModels.pullback X π R := by
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_eq_spanIn_singleton_of_dominates L hX hR₀ hπ hR hRR₀]
    exact Submodule.subset_span rfl
  obtain ⟨hpRR, n, hn⟩ := hm.2.2 hpR
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_monomials_of_mem_radical (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_eq_spanIn_singleton_of_dominates L hX hR₀ hπ hS (dominates_trans hSR hRR₀)) (hSR.1 hm.1) hm.2.1
    ⟨hSR.1 hpRR, n, mem_spanIn_singleton_iff.2 ⟨r, hSR.1 hr, e⟩⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.toFun_pos_of_mem_monomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (hpp : IsPrincipalUniformizer F) {x R₀ : Subalgebra k K} {m : K}
    (hR₀ : R₀ ∈ F.X) (hxR₀ : Desingularization.LogRegularModels.Dominates x R₀) (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) x) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube {x}) :
    0 < w.v m := by
  obtain ⟨hwX, h1, x', hx', hc⟩ := hw
  rw [Set.mem_singleton_iff] at hx'
  subst hx'
  obtain ⟨p, hp⟩ := hpp R₀ hR₀
  have hle : R₀ ≤ w.R := hxR₀.1.trans hc.1
  have e := L.idls.gen F.var F.idl hR₀ hwX hle
  rw [hp, spanIn_spanIn_of_le hle] at e
  rw [e, mem_spanIn_singleton_iff] at h1
  obtain ⟨r, hr, e1⟩ := h1
  have hpx : p ∈ Desingularization.LogRegularModels.pullback F.X F.π x' := mem_pullback_of_dominates hR₀ hxR₀ (by rw [hp]; exact Submodule.subset_span rfl)
  obtain ⟨-, n, hn⟩ := hm.2.2 hpx
  obtain ⟨s, hs, e2⟩ := mem_spanIn_singleton_iff.1 hn
  have hmw : m ∈ w.R := hc.1 hm.1
  have hu : Desingularization.LogRegularModels.IsUnitIn w.R m := by
    refine ⟨hmw, hm.2.1, ?_⟩
    have : m⁻¹ = r ^ n * s := by
      have h1' : (1 : K) = r ^ n * s * m := by rw [mul_assoc, ← e2, ← mul_pow, ← e1, one_pow]
      field_simp [hm.2.1]
      linear_combination h1'
    rw [this]
    exact mul_mem (pow_mem hr n) (hc.1 hs)
  rcases (w.nonneg m).lt_or_eq with h | h
  · exact h
  · exact absurd ((w.supp m hmw).1 h.symm) (not_not.2 hu)
end

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
