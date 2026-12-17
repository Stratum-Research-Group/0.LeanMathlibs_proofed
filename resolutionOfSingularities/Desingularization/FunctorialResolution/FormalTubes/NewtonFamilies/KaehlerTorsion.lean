import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Conditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

theorem kaehler_torsion_bounded : KaehlerTorsionBounded.{u} := by
  unfold KaehlerTorsionBounded
  intro k B _ _ _ F
  let _ : Algebra k[X] B := polynomialAlgebraOf F.parameter
  have := F.finiteType
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k[X] B
  have : IsNoetherian B Ω[B⁄k[X]] := inferInstance
  let f : ℕ →o Submodule B Ω[B⁄k[X]] :=
    ⟨fun n => Submodule.torsionBy B Ω[B⁄k[X]] (F.parameter ^ n), fun a b hab x hx => by
      rw [Submodule.mem_torsionBy_iff] at hx ⊢
      rw [← Nat.add_sub_cancel' hab, pow_add, mul_comm, mul_smul, hx, smul_zero]⟩
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  refine ⟨e, fun ω n hn => ?_⟩
  rcases le_total n e with h | h
  · rw [← Nat.add_sub_cancel' h, pow_add, mul_comm, mul_smul, hn, smul_zero]
  · have hmem : ω ∈ f n := (Submodule.mem_torsionBy_iff _ _).mpr hn
    rw [← he n h] at hmem
    exact (Submodule.mem_torsionBy_iff _ _).mp hmem

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
