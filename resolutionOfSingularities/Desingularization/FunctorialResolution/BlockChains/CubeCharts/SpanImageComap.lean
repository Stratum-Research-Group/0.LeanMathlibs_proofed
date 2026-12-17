import Desingularization.SemistableReduction.CubeCharts.SpanImageComap
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.MonomialGeneratorOfPrincipal
open scoped BigOperators

namespace Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialIdeals.span_eq_of_integralClosureIdeal_eq (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {R O : Subalgebra k K}
    {I I' : Set K} (hR : Desingularization.LogRegularModels.spanIn R I = I) (hR' : Desingularization.LogRegularModels.spanIn R I' = I') (e : Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.integralClosureIdeal R I') (hO : IsValuationSubalgebra O)
    (hRO : R ≤ O) : Submodule.span O I = Submodule.span O I' := by
  have key : ∀ {X Y : Set K}, Desingularization.LogRegularModels.spanIn R X = X → Desingularization.LogRegularModels.integralClosureIdeal R X = Desingularization.LogRegularModels.integralClosureIdeal R Y →
      Submodule.span O X ≤ Submodule.span O Y := by
    intro X Y hX eXY
    rw [Submodule.span_le]
    intro x hx
    have h1 : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R X := (hL.icl.span (R := R) (I := X)).2.2.1 (by rw [hX]; exact hx)
    rw [eXY] at h1
    exact (hL.icl.val.1 h1) O hO hRO
  exact le_antisymm (key hR e) (key hR' e.symm)
end Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
