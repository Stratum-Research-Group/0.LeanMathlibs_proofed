import Desingularization.WeakFactorization.Fans.MultiplicityExchange
import Desingularization.WeakFactorization.Fans.MultiplicityReplacementFormula
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

theorem multiplicity_replacement_formula : MultiplicityReplacementFormula := by
  intro m γ u v c hγ hu hv hγ' hrel
  have h := multiplicity_exchange_formula m γ u v 1 c hγ hu hv one_ne_zero (by rw [one_smul]; exact hrel)
  simpa using h

end Desingularization.WeakFactorization.Fans
