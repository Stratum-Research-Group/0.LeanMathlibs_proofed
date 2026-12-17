import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe w

variable {p : ℕ} [Fact p.Prime] {r c : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem isRegular_quotient_monomialIdeal_of_isBoundaryPrime (hL : FlatOfFlatModRegularElement.{w}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, w}) (T : ToricChart p Q c S) (z : Ideal S) [z.IsPrime] (h : IsBoundaryPrime T z) :
    letI := algebraMonoidAlgebra T.toToricFPair
    (∀ E, IsMonoidIdeal Q E → ∀ x : LocalizationAt z, algebraMap S (LocalizationAt z) T.definingElement * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) E → x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) E) ∧
    (∀ E, IsMonoidIdeal Q E → ∀ q : Q,
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.definingElement) q ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) E ↔ ∃ f ∈ unitFace ULiftInt Q S z, (q : Fin r → ℤ) + f ∈ E) ∧
    (∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) E ⊓ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) E' = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) (E ∩ E') ∧
      ∀ q : Q, ∀ f : LocalizationQuotient z T.definingElement, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.definingElement) q * f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) E ↔
        f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ E}) ∧
    (∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (g : (Fin r → ℤ) → LocalizationQuotient z T.definingElement),
      (↑s ⊆ (Q : Set (Fin r → ℤ))) → IsAntichainModFace Q (unitFace ULiftInt Q S z) s →
      (∀ q ∈ s, g q ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) (nonUnitExponents ULiftInt Q S z)) →
      ((∑ q ∈ s, monomialOrZero ULiftInt Q (LocalizationQuotient z T.definingElement) q * g q) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) E ↔
        ∀ q ∈ s, monomialOrZero ULiftInt Q (LocalizationQuotient z T.definingElement) q ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.definingElement) E)) := by
  letI := algebraMonoidAlgebra T.toToricFPair
  exact quotientMonomialIdealProperties ULiftInt.{w} Q _ S z T.definingElement (flatToricBoundaryHypothesesOfToricChart_of_flat_regular hL hE p Q S T z h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
