import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable (p : ℕ) [Fact p.Prime]

theorem coefficientFieldExchange : CoefficientFieldExchange.{u} p := by
  intro Ω _ _ w κ L _hκ D hDfg hD ρ₀ hρ₀ hcen κ' ι₀ ρ hρ hsurj hker hmove hκ' L'
  constructor
  · let D0 : Subalgebra κ' Ω := ⊥
    let e : κ →+* centerLocalizationSubring w D := κ.subtype.codRestrict (centerLocalizationSubring w D) fun c =>
      ⟨(c : Ω), D.algebraMap_mem c, 1, D.one_mem, map_one w, (div_one _).symm⟩
    let j : κ' →+* centerLocalizationSubring w D0 := κ'.subtype.codRestrict (centerLocalizationSubring w D0) fun c =>
      ⟨(c : Ω), D0.algebraMap_mem c, 1, D0.one_mem, map_one w, (div_one _).symm⟩
    refine ⟨D0, centerLocalizationSubring w D0, ⊥, (Ideal.Quotient.mk ⊥).comp (j.comp (ι₀.comp e)), ρ,
      Subalgebra.fg_bot, ?_, rfl, hρ, ?_, ?_⟩
    · intro x hx
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
      refine ⟨L'.algebraMap_mem c, ?_⟩
      by_cases hc : c = 0
      · simp [hc]
      · exact (hκ' c hc).le
    · intro x hx
      rw [Ideal.mem_bot.1 hx]; simp
    · intro a y hy
      have h1 : y = j (ι₀ (e a)) := by
        have := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hy
        exact sub_eq_zero.1 (Ideal.mem_bot.1 this)
      rw [h1]
      exact hmove (e a)
  · let φ : κ' ≃+* (centerLocalizationSubring w D ⧸ RingHom.ker ι₀) :=
      (RingHom.quotientKerEquivOfSurjective hsurj).symm
    refine ⟨D, centerLocalizationSubring w D, RingHom.ker ι₀, φ.toRingHom, max ρ ρ₀, hDfg, hD, rfl,
      max_lt hρ hρ₀, ?_, ?_⟩
    · intro x hx
      exact (hcen x x.2 ((hker x).1 hx)).trans (le_max_right _ _)
    · intro a y hy
      have h1 : ι₀ y = a := by
        have := congrArg (RingHom.quotientKerEquivOfSurjective hsurj) hy
        simpa [φ] using this
      rw [← h1, Valuation.map_sub_swap]
      exact (hmove y).trans (le_max_left _ _)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange
