import Desingularization.SemistableReduction.LocalDominatingModels.MonomialSpans
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PrincipalIdealPullbacks
namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_eq_of_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {R S : Subalgebra k K} (h : R ≤ S) {P Q : Set K} (e : Desingularization.LogRegularModels.integralClosureIdeal R P = Desingularization.LogRegularModels.integralClosureIdeal R Q) :
    Desingularization.LogRegularModels.integralClosureIdeal S P = Desingularization.LogRegularModels.integralClosureIdeal S Q := by
  have sub : ∀ {T : Subalgebra k K} {X : Set K}, X ⊆ Desingularization.LogRegularModels.integralClosureIdeal T X := fun {T X} x hx => L.icl.span.2.2.1 (subset_span hx)
  have a : ∀ {X Y : Set K}, Desingularization.LogRegularModels.integralClosureIdeal R X = Desingularization.LogRegularModels.integralClosureIdeal R Y → X ⊆ Desingularization.LogRegularModels.integralClosureIdeal S Y := fun {X Y} e' =>
    (sub.trans e'.le).trans (L.icl.mono h sub)
  exact Set.Subset.antisymm (L.icl.mono le_rfl (a e)) (L.icl.mono le_rfl (a e.symm))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_spanIn (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {S : Subalgebra k K} (P : Set K) : Desingularization.LogRegularModels.integralClosureIdeal S (Desingularization.LogRegularModels.spanIn S P) = Desingularization.LogRegularModels.integralClosureIdeal S P := L.icl.span.2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.exists_spanIn_eq_singleton_iff_of_pow_mul (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {S : Subalgebra k K} (hN : BirationalAlgebra.IsNormal S) (hL : BirationalAlgebra.IsLocalSubalgebra S) {P T : Set K} {g : K}
    (hg : g ≠ 0) (d : ℕ) (hPQ : Desingularization.LogRegularModels.integralClosureIdeal S P = Desingularization.LogRegularModels.integralClosureIdeal S ((span S {g ^ d} * span S T : Submodule S K) : Set K)) :
    (∃ h, Desingularization.LogRegularModels.spanIn S P = Desingularization.LogRegularModels.spanIn S {h}) ↔ (∃ n, Desingularization.LogRegularModels.spanIn S T = Desingularization.LogRegularModels.spanIn S {n}) := by
  constructor
  · rintro ⟨h, eh⟩
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal S ((span S {g ^ d} * span S T : Submodule S K) : Set K) = Desingularization.LogRegularModels.spanIn S {h} := by
      rw [← hPQ, ← _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_spanIn L P, eh, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_spanIn L, L.icl.princ hN]
    have e2 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.spanIn_eq_singleton_of_integralClosureIdeal_eq L hN e1
    unfold Desingularization.LogRegularModels.spanIn at e2; rw [span_coe_eq_restrictScalars, restrictScalars_self] at e2
    have e3 := SetLike.coe_injective e2
    by_cases h0 : h = 0
    · subst h0
      refine ⟨0, ?_⟩
      unfold Desingularization.LogRegularModels.spanIn; congr 1
      rw [span_singleton_eq_bot.2 rfl, span_eq_bot]
      intro t ht
      have : g ^ d * t ∈ span S {g ^ d} * span S T := mul_mem_mul (mem_span_singleton_self _) (subset_span ht)
      rw [e3, span_singleton_eq_bot.2 rfl, mem_bot] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hg)
    · rw [mul_comm] at e3
      obtain ⟨a, -, ea⟩ := L.base.princ_factor hL h0 e3
      exact ⟨a, by unfold Desingularization.LogRegularModels.spanIn; rw [ea]⟩
  · rintro ⟨n, en⟩
    have e0 : span S T = span S {n} := by
      unfold Desingularization.LogRegularModels.spanIn at en; exact SetLike.coe_injective en
    rw [e0, span_mul_span, Set.singleton_mul_singleton] at hPQ
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal S P = Desingularization.LogRegularModels.spanIn S {g ^ d * n} := by rw [hPQ]; exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_spanIn L _).trans (L.icl.princ hN)
    exact ⟨_, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.spanIn_eq_singleton_of_integralClosureIdeal_eq L hN e1⟩
end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
