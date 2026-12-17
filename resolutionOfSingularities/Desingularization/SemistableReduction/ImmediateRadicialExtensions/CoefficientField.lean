import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassDivisorDefs
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem existsTerminalOfBoundedDerivations_of_coefficientField (h1 : ExistsConvergentStableFamily k) (h2 : ExistsWeierstrassDivisor k) (h3 : ExistsCoefficientField k Ω w) (h4 : ExistsFinsetDeterminingRanks k Ω w) :
    ExistsTerminalOfBoundedDerivationsOverconvergent k Ω w := by
  intro L hL ht ho
  obtain ⟨S, hS0, hS⟩ := h4 L hL
  obtain ⟨θ, ρ, c, A, hst, hd, hs⟩ := h1 L _ hL ht ho S hS0
  obtain ⟨W, hW⟩ := h2 L _ θ ρ c A hst
  obtain ⟨l, e1, e2, e3, e4, e5⟩ := h3 L hL ht θ ρ c A W hst hd hW
  have key := hS l e4 fun s hs' => e5 s (hs s hs').1 (hs s hs').2
  exact ⟨l, W, e1, e2, e3, key.1, key.2⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields
