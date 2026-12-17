import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.FiniteGeneration
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.exists_finite_generators_of_fg {M : Type u} [CommMonoid M] [hM : Monoid.FG M] (K : Set M) :
    ∃ s : Finset M, (↑s ⊆ K) ∧ ∀ k ∈ K, ∃ i ∈ s, ∃ p : M, k = i * p := by
  classical
  obtain ⟨g, hg⟩ := Monoid.isMulFG_iff.1 hM
  let π : (g → ℕ) → M := fun a => ∏ i : g, i.1 ^ a i
  have hsurj : Function.Surjective π := by
    intro x
    have hx : x ∈ Submonoid.closure (g : Set M) := by rw [hg]; trivial
    obtain ⟨a, ha⟩ := Submonoid.mem_closure_finset'.1 hx
    exact ⟨a, ha.symm⟩
  have hadd : ∀ a b : g → ℕ, π (a + b) = π a * π b := by
    intro a b
    simp only [π, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  let S : Set (g → ℕ) := π ⁻¹' K
  have hS : S.IsPWO := Set.isPWO_of_wellQuasiOrderedLE S
  have hfin : {x | Minimal (· ∈ S) x}.Finite :=
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (hS.mono (setOfPred_minimal_subset _))
  refine ⟨(hfin.image π).toFinset, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hz.1
  · intro k hk
    obtain ⟨c, rfl⟩ := hsurj k
    have hc : c ∈ S := hk
    obtain ⟨z, hzc, hz⟩ := hS.exists_le_minimal hc
    refine ⟨π z, ?_, π (c - z), ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact ⟨z, hz, rfl⟩
    · rw [← hadd]
      congr 1
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      exact (Nat.add_sub_cancel' (hzc i)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.finiteGenerationCondition_of_fg {M : Type u} [CommMonoid M] [Monoid.FG M] (φ : (M →* Multiplicative ℕ) → ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsFinitelyGeneratedPositiveLocus φ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.exists_finite_generators_of_fg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.finite_generation : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyFinitelyGeneratedPositiveLocus.{u} := by
  intro M _ B ψ hH
  have : Monoid.FG M := hH.1.2.2.1
  exact ⟨0, 1, Nat.one_pos, fun N _ j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.finiteGenerationCondition_of_fg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N (j * 1))⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.FiniteGeneration
