import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.IntegrallyClosedMonoidAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelMonoidAlgebra
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality AddMonoidAlgebra

theorem logSmoothChartIntegrallyClosed {kk : Type u} [Field kk] (g : RankOneBase kk) : LogSmoothChartIntegrallyClosed g := by
  intro L Ks _ _ r s m t e z _ hli
  have hphi := monomialEval_injective e _ z (Fin.elim0 : Fin 0 → Ks) hli
  have : IsDomain (AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ))) :=
    Function.Injective.isDomain (monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → Ks)).toRingHom hphi
  have := isIntegrallyClosed_addMonoidAlgebra L.valuation r s 0
  have : IsIntegrallyClosedIn (levelMonoidAlgebra L s 0 t)
      (AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ))) :=
    isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, mem_levelMonoidAlgebra_of_isIntegral L t x hx⟩, rfl⟩⟩
  have : IsIntegrallyClosed (levelMonoidAlgebra L s 0 t) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _
      (AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ)))
  rw [← map_monomialEval_levelMonoidAlgebra_eq L t e z (Fin.elim0 : Fin 0 → Ks)]
  exact IsIntegrallyClosed.of_equiv
    ((levelMonoidAlgebra L s 0 t).equivMapOfInjective
      ((monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → Ks)).restrictScalars L.valuation.integer) hphi).toRingEquiv

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
