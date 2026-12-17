import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe w

structure IsBoundaryPrime {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricAdicChartPair p Q c S) (z : Ideal S) :
    Prop where
  pz : (p : S) ∈ z
  αz : T.uniformizerCharacter ∈ z

def BoundaryPrimeFlatToricHypotheses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type w) [CommRing S] (T : ToricAdicChartPair p Q c S)
    (z : Ideal S) [z.IsPrime], IsBoundaryPrime T z →
    letI := algebraMonoidAlgebra T.toToricFPair
    FlatToricBoundaryHypotheses.{w} ULiftInt Q (p : ULiftInt) S z T.boundaryEquation

def BoundaryKrullDimFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type w) [CommRing S] (T : ToricAdicChartPair p Q c S)
    (z : Ideal S) [z.IsPrime], IsBoundaryPrime T z →
    letI := algebraMonoidAlgebra T.toToricFPair
    ringKrullDim (LocalizationQuotient z T.boundaryEquation) = ((rankModSpan (unitFace ULiftInt Q S z) : ℕ) : WithBot ℕ∞) +
      ringKrullDim (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z)))

def BoundaryStratumRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type w) [CommRing S] (T : ToricAdicChartPair p Q c S)
    (z : Ideal S) [z.IsPrime], IsBoundaryPrime T z →
    letI := algebraMonoidAlgebra T.toToricFPair
    IsDomain (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z))) ∧
    ∃ (c' : ℕ) (y : Fin c' → LocalizationAt z),
      Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z) ⊔ Ideal.span (Set.range y) =
        IsLocalRing.maximalIdeal (LocalizationAt z) ∧
      ringKrullDim (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z))) = (c' : WithBot ℕ∞)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
