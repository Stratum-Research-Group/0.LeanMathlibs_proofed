import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames
variable (k : Type u) [Field k] (p : ℕ)

def ToDiscCoordinates : Prop := ForallFlatLevel k p fun {_ P _ _ _ _ _ _ n _ j _} _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W),
  ∃ χ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q, IsAutFixingOrigin χ ∧ ∀ (m : Fin (j + 1)) (x : Z.N), (x : Z.E.Q) = Z.κ (Y.T.u m) →
    Z.taylor x - C (x : Z.E.Q) = subst (fun l => (subst (fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l')))
      (map (Z.E.i : P →+* Z.E.Q) (W.φ l)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) (χ m)

end Desingularization.SemistableReduction.ArtinSchreierDiscs
