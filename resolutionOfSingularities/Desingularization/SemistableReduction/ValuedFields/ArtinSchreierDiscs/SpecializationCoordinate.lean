import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ReductionSetting
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
variable (k : Type u) [Field k] (p : ℕ)

def specializationCoord : Prop := SatisfiedByAllFlatCharts k p fun {_ P _ _ _ _ _ _ n _ j _} _ Y => ∀ (W : FlowDatum Y) (Z : InitialData W),
  ∃ χ : Fin (j + 1) → series (j + 1) Z.E.Q, autIdentityComponent χ ∧ ∀ (m : Fin (j + 1)) (x : Z.N), (x : Z.E.Q) = Z.κ (Y.T.u m) →
    Z.taylorExpansion x - C (x : Z.E.Q) = subst (fun l => (subst (fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l')))
      (map (Z.E.i : P →+* Z.E.Q) (W.φ l)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) (χ m)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
