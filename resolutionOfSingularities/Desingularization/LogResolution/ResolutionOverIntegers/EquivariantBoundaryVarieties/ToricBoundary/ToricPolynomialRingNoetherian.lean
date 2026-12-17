import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem fg_of_isFace {r : ℕ} {Q G : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) (hG : IsFace Q G) : G.FG := by
  classical
  obtain ⟨s, hs, -⟩ := hQ.exists_minimal_closure_eq
  let generators := s.filter (· ∈ G)
  refine (AddSubmonoid.fg_iff _).2 ⟨↑generators, ?_, generators.finite_toSet⟩
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    intro x hx
    simp only [generators, Finset.coe_filter] at hx
    exact hx.2
  · intro x hxG
    have hxQ : x ∈ AddSubmonoid.closure (s : Set (Fin r → ℤ)) := hs ▸ hG.1 hxG
    revert hxG
    induction hxQ using AddSubmonoid.closure_induction with
    | mem y hy =>
      intro hyG
      exact AddSubmonoid.subset_closure (by simp only [generators, Finset.coe_filter]; exact ⟨hy, hyG⟩)
    | zero => intro _; exact AddSubmonoid.zero_mem _
    | add y w hy hw ihy ihw =>
      intro hyw
      have hyQ : y ∈ Q := hs ▸ hy
      have hwQ : w ∈ Q := hs ▸ hw
      exact AddSubmonoid.add_mem _ (ihy (hG.2 y hyQ w hwQ hyw)) (ihw (IsFace.right_mem_of_add_mem Q hG hyQ hwQ hyw))

theorem isNoetherianRing_toricPolynomialRing (k : Type u) [CommRing k] [IsNoetherianRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (c : ℕ) (hQ : Q.FG) : IsNoetherianRing (ToricPolynomialRing k Q c) := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  have : IsNoetherianRing (AddMonoidAlgebra k Q) :=
    Algebra.FiniteType.isNoetherianRing k (AddMonoidAlgebra k Q)
  infer_instance

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
