import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u w

abbrev ULiftInt : Type w := ULift.{w} ℤ

noncomputable def algebraMonoidAlgebra {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricFPair p Q c S) :
    Algebra (AddMonoidAlgebra (ULiftInt.{w}) Q) S :=
  letI : Algebra ULiftInt.{w} S := ((Int.castRingHom S).comp (ULift.ringEquiv.{0, w}).toRingHom).toAlgebra
  (AddMonoidAlgebra.lift (ULiftInt.{w}) S Q T.χ).toRingHom.toAlgebra

structure SubalgebraToricChart {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) (A : Subalgebra Λ K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) where
  toric : IsToric Q
  αint : IsInterior Q α
  noeth : IsNoetherianRing A
  c : ℕ
  y : Fin c → K
  ymem : ∀ i, y i ∈ A
  emem : ∀ q ∈ Q, unitMonomial e q ∈ A
  S : Type u
  [instCommRingChartRing : CommRing S]
  T : ToricChart p Q c S
  hα : (T.α : Fin r → ℤ) = α
  O : ToricFChartOf T A (Ideal.span {(⟨unitMonomial e α, emem α αint.1⟩ : A)})
  echi : ∀ q : Q, O.ι ⟨unitMonomial e q, emem q q.2⟩ = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q))
  ey : ∀ i, O.ι ⟨y i, ymem i⟩ = Ideal.Quotient.mk _ (T.y i)

attribute [instance] SubalgebraToricChart.instCommRingChartRing

structure IsBoundaryPrime {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricChart p Q c S) (z : Ideal S) :
    Prop where
  pz : (p : S) ∈ z
  αz : T.interiorCharacter ∈ z

def FlatToricBoundaryHypothesesOfToricChart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type w) [CommRing S] (T : ToricChart p Q c S)
    (z : Ideal S) [z.IsPrime], IsBoundaryPrime T z →
    letI := algebraMonoidAlgebra T.toToricFPair
    FlatToricBoundaryHypotheses.{w} ULiftInt Q (p : ULiftInt) S z T.definingElement

def ToricChartKrullDimEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type w) [CommRing S] (T : ToricChart p Q c S)
    (z : Ideal S) [z.IsPrime], IsBoundaryPrime T z →
    letI := algebraMonoidAlgebra T.toToricFPair
    ringKrullDim (LocalizationQuotient z T.definingElement) = ((rankModSpan (unitFace ULiftInt Q S z) : ℕ) : WithBot ℕ∞) +
      ringKrullDim (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z)))

def ToricChartBoundaryQuotientIsRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type w) [CommRing S] (T : ToricChart p Q c S)
    (z : Ideal S) [z.IsPrime], IsBoundaryPrime T z →
    letI := algebraMonoidAlgebra T.toToricFPair
    IsDomain (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z))) ∧
    ∃ (c' : ℕ) (y : Fin c' → LocalizationAt z),
      Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z) ⊔ Ideal.span (Set.range y) =
        IsLocalRing.maximalIdeal (LocalizationAt z) ∧
      ringKrullDim (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z))) = (c' : WithBot ℕ∞)

def ExistsFlatLocalMapToToricChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (α : Fin r → ℤ) (T : SubalgebraToricChart p A Q e α), ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R →
  ∃ (z : Ideal T.S) (_ : z.IsPrime), IsBoundaryPrime T.T z ∧ ∃ φ : R →+* LocalizationQuotient z T.T.definingElement, IsLocalHom φ ∧ φ.Flat ∧
    ∀ (a : A) (ha : (a : K) ∈ R) (s : T.S), T.O.ι a = Ideal.Quotient.mk _ s →
      φ ⟨a, ha⟩ = Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
