import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependentAppend
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussVariableCorank
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace StabilizingChartTheoremCorankSucc

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

namespace AdjoinedVariable

theorem isValuedFunctionFieldOverGround_sup_adjoin (hB : IsLargeHahnField k Ω) {L : IntermediateField k Ω} (hL : IsValuedFunctionFieldOverGround κg L) (u₀ : Ω) :
    IsValuedFunctionFieldOverGround κg (L ⊔ k⟮u₀⟯) :=
  IsValuedFunctionFieldOverGround.sup_adjoin (fun c hc => by simpa using hB.triv c hc)
    hL (Set.finite_singleton u₀)

theorem isAffineModel_sup_adjoin (hB : IsLargeHahnField k Ω) {L : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) L A)
    {u₀ : Ω} (hu1 : normValuation Ω u₀ ≤ 1) : IsAffineModel κg (normValuation Ω) (L ⊔ k⟮u₀⟯) (A ⊔ Algebra.adjoin k {u₀}) := by
  have h := hA.sup_adjoin (normValuation_algebraMap_eq_one_of_isLargeHahnField hB) {u₀}
    (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact hu1)
  rw [Finset.coe_singleton] at h
  exact h

end AdjoinedVariable

end StabilizingChartTheoremCorankSucc

end Desingularization.LogResolution.PushedBall
