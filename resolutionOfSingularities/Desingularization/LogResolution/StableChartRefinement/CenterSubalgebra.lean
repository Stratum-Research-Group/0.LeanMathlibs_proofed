import Desingularization.LogResolution.StableChartRefinement.ExtendedSeriesHom
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace CenterSubalgebra
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_inj]; simp

theorem le_centerSubalgebra (X : Subalgebra k Ω) : X ≤ centerSubalgebra (normValuation Ω) X := fun x hx =>
  ⟨x, hx, 1, one_mem _, by simp, by simp⟩

theorem inv_mem_centerSubalgebra {X : Subalgebra k Ω} {h : Ω} (hh : h ∈ X) (h1 : normValuation Ω h = 1) : h⁻¹ ∈ centerSubalgebra (normValuation Ω) X :=
  ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩

end CenterSubalgebra
end Desingularization.LogResolution.PushedBall
