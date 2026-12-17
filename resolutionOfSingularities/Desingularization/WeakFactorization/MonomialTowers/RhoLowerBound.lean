import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem rhoLowerBound_le_trdeg : OrderBound k := by
  intro K _ _ X π II R n _ hM hR _ hO
  obtain ⟨P⟩ := hM R hR
  have hsub := Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun j : Fin P.coefficient' =>
    LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R))
  have hinj := Fintype.card_le_of_injective P.unit P.unit_injective
  simp only [Fintype.card_fin] at hsub hinj
  rw [P.coordinates.dim]
  have := hO P
  exact_mod_cast (show n ≤ P.coordinates.r + P.coordinates.c + P.coordinates.d by omega)

end Desingularization.WeakFactorization.MonomialTowers
