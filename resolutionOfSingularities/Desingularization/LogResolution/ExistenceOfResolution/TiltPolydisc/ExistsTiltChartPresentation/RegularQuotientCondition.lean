import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.RegularQuotientCondition
section
section
open IsLocalRing
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.LocalizedEquationQuotientIsRegular : Prop :=
  ∀ (kb Kb : Type u) [Field kb] [Field Kb] [Algebra kb Kb] (p : ℕ) [Fact p.Prime] (n : ℕ) (S' : Type u) [CommRing S']
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (A' Rb : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S') (hAR : A' ≤ Rb) [IsLocalRing Rb],
    Function.Surjective σ' → RingHom.ker σ' = Ideal.span {(p : S')} → z.IsPrime → Rb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' →
    (∀ a : A', (a : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ ∃ s ∈ z, σ' s = a) → IsRegularLocalRing Rb →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => (⟨((σ' (C'.coord (C'.xs.orderEmbOfFin rfl i)) : A') : Kb),
      hAR (σ' (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩ : Rb)) →
    C'.xs.Nonempty → (p : S') ∈ z → C'.equation p ∈ z →
    ∃ (hz : (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).IsPrime),
      letI := hz
      IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => algebraMap _ (Localization.AtPrime
        (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) (Ideal.Quotient.mk (Ideal.span {C'.equation p})
          (C'.coord (C'.xs.orderEmbOfFin rfl i))))

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.RegularQuotientCondition
