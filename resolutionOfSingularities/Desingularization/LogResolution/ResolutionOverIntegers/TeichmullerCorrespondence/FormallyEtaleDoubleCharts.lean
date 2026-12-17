import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure FormallyEtaleDoubleChart (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] where
  n : ℕ
  S : Type u
  instCommRingCarrier : CommRing S
  algΛ : Λ →+* S
  algkb : kb →+* (S ⧸ @Ideal.span S instCommRingCarrier.toSemiring {(p : S)})
  C : @LogChart n S instCommRingCarrier
  R : Subalgebra Λ K
  Rb : Subalgebra kb Kb
  πR : R
  πRb : Rb
  ι : @RingHom R (S ⧸ @Ideal.span S instCommRingCarrier.toSemiring {@LogChart.equation n S instCommRingCarrier p C}) _ (Ideal.Quotient.commRing _).toNonAssocSemiring
  ιb : @RingHom Rb (S ⧸ @Ideal.span S instCommRingCarrier.toSemiring {(p : S)}) _ (Ideal.Quotient.commRing _).toNonAssocSemiring
  ιΛ : ∀ a : Λ, ι (algebraMap Λ R a) = Ideal.Quotient.mk _ (algΛ a)
  ιkb : ∀ a : kb, ιb (algebraMap kb Rb a) = algkb a
  etale : ι.FormallyEtale
  etaleb : ιb.FormallyEtale
  hπ : ι πR = Ideal.Quotient.mk _ (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i)
  hπb : ιb πRb = Ideal.Quotient.mk _ (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i)
  modπ : ∀ m : ℕ, (∀ s : S, ∃ x : R, ∃ y : S, Ideal.Quotient.mk _ s - ι x =
      Ideal.Quotient.mk _ ((∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) ∧
    ∀ x : R, (∃ y : S, ι x = Ideal.Quotient.mk _ ((∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) → ∃ z : R, x = πR ^ m * z
  modπb : ∀ m : ℕ, (∀ s : S, ∃ x : Rb, ∃ y : S, Ideal.Quotient.mk _ s - ιb x =
      Ideal.Quotient.mk _ ((∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) ∧
    ∀ x : Rb, (∃ y : S, ιb x = Ideal.Quotient.mk _ ((∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) → ∃ z : Rb, x = πRb ^ m * z

attribute [instance] FormallyEtaleDoubleChart.instCommRingCarrier

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

def FormallyEtaleDoubleChart.IsChartLiftOf (V : PerfectCompleteValuation p O) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : UntiltPoint V Λ K) (j : D.S →+* WittVector p O) : Prop :=
  ∃ h : ∀ x : D.R, (x : K) ∈ P.R,
    (∀ a : Λ, j (D.algΛ a) = algebraMap Λ (WittVector p O) a) ∧
    (∃ τ₀, IsPointLift V D.C j τ₀) ∧ IsDistinguished V (j (D.C.equation p)) ∧
    Ideal.span {j (D.C.equation p)} = Ideal.span {P.ξ} ∧
    ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      P.η ⟨(x : K), h x⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s))

def FormallyEtaleDoubleChart.IsChartTiltOf (V : PerfectCompleteValuation p O) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O) : Prop :=
  ∃ h : ∀ x : D.Rb, (x : Kb) ∈ τP.R,
    (∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ s = algebraMap kb O a) ∧
    IsTiltPoint V D.C τ ∧ ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      τP.η ⟨(x : Kb), h x⟩ = algebraMap O (FractionRing O) (τ s)

def FormallyEtaleDoubleChart.Corresponds (V : PerfectCompleteValuation p O) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : UntiltPoint V Λ K) (τP : TiltPoint V kb Kb) : Prop :=
  ∃ (j : D.S →+* WittVector p O) (τ : D.S →+* O), D.IsChartLiftOf V P j ∧ D.IsChartTiltOf V τP τ ∧ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
