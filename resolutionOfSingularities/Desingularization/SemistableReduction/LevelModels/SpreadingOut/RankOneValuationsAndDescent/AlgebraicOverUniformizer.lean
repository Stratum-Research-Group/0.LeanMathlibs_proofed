import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RootsModuloPrime
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk]

theorem isAlgebraic_adjoin_uniformizer (g : ValuedGround kk) (x : g.Eb) : IsAlgebraic (Algebra.adjoin kk {g.π}) x := by
  set F₁ : IntermediateField kk g.Eb := IntermediateField.adjoin kk {g.π} with hF₁
  set M : IntermediateField F₁ g.Eb := algebraicClosure F₁ g.Eb with hM
  have hE₀M : ∀ y : g.E₀, (y : g.Eb) ∈ M := fun y => (mem_algebraicClosure_iff).mpr (g.tr1 y y.2)
  let ι : g.E₀ →+* M := (algebraMap g.E₀ g.Eb).codRestrict M hE₀M
  obtain ⟨p, hp0, hp⟩ := g.algc x
  have h1 : IsAlgebraic M x := by
    refine ⟨p.map ι, (Polynomial.map_ne_zero_iff ι.injective).mpr hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    exact hp
  have h2 : IsAlgebraic F₁ x := h1.restrictScalars F₁
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin kk {g.π})
    (IntermediateField.adjoin kk {g.π}) g.Eb).mpr h2

theorem exists_eval₂_aeval_uniformizer_eq_zero (g : ValuedGround kk) (x : g.Eb) :
    ∃ Q : kk[X][X], Q ≠ 0 ∧ eval₂ ((aeval g.π : kk[X] →ₐ[kk] g.Eb) : kk[X] →+* g.Eb) x Q = 0 := by
  obtain ⟨P, hP0, hP⟩ := isAlgebraic_adjoin_uniformizer g x
  let f : kk[X] →+* Algebra.adjoin kk {g.π} :=
    ((aeval g.π : kk[X] →ₐ[kk] g.Eb) : kk[X] →+* g.Eb).codRestrict (Algebra.adjoin kk {g.π})
      (fun a => aeval_mem_adjoin_singleton kk g.π)
  have hf : Function.Surjective f := by
    rintro ⟨c, hc⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, Subtype.ext ha⟩
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective f hf P
  refine ⟨Q, fun h0 => hP0 (by rw [← hQ, h0, Polynomial.map_zero]), ?_⟩
  rw [← hQ, aeval_def, eval₂_map] at hP
  exact hP

end Desingularization.SemistableReduction.LevelSubrings
