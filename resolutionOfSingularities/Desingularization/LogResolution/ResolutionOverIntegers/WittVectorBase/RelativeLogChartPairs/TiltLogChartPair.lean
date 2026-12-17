import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.TiltZariskiCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

section
variable {Λ kb K : Type u} [CommRing Λ] [CommRing kb] [Field K] [Algebra kb K]

structure TiltZariskiChart (red : Λ →+* kb) (p : ℕ) (π : IdealSheaf kb K) (U : PointSpace kb K) where
  n : ℕ
  S : Type u
  [instCommRingCarrier : CommRing S]
  C : RelativeLogChart Λ n S
  A : Subalgebra kb K
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A
  sub : spec A ⊆ U
  σ : S →+* A
  surj : Function.Surjective σ
  ker : RingHom.ker σ = Ideal.span {C.equation p}
  pi : ∀ R ∈ spec A, π R = spanIn R {((σ (∏ i, C.coord i ^ C.α i) : A) : K)}
  base : σ.comp C.structureMap = (algebraMap kb A).comp red

attribute [instance] TiltZariskiChart.instCommRingCarrier

end

section
variable {p : ℕ} [Fact p.Prime]

structure RelativeLogChartPair (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] where
  n : ℕ
  S : Type u
  instCommRingCarrier : CommRing S
  algΛ : Λ →+* S
  algkb : kb →+* (S ⧸ @Ideal.span S instCommRingCarrier.toSemiring {(p : S)})
  C : @RelativeLogChart Λ _ n S instCommRingCarrier
  baseHom_eq_structureMap : algΛ = @RelativeLogChart.structureMap Λ _ n S instCommRingCarrier C
  R : Subalgebra Λ K
  Rb : Subalgebra kb Kb
  πR : R
  πRb : Rb
  ι : @RingHom R (S ⧸ @Ideal.span S instCommRingCarrier.toSemiring {@RelativeLogChart.equation Λ _ n S instCommRingCarrier p C}) _ (Ideal.Quotient.commRing _).toNonAssocSemiring
  ιb : @RingHom Rb (S ⧸ @Ideal.span S instCommRingCarrier.toSemiring {(p : S)}) _ (Ideal.Quotient.commRing _).toNonAssocSemiring
  ιΛ : ∀ a : Λ, ι (algebraMap Λ R a) = Ideal.Quotient.mk _ (algΛ a)
  ιkb : ∀ a : kb, ιb (algebraMap kb Rb a) = algkb a
  etale : ι.FormallyEtale
  etaleb : ιb.FormallyEtale
  hπ : ι πR = Ideal.Quotient.mk _ (∏ i, (@RelativeLogChart.coord Λ _ n S instCommRingCarrier C i) ^ C.α i)
  hπb : ιb πRb = Ideal.Quotient.mk _ (∏ i, (@RelativeLogChart.coord Λ _ n S instCommRingCarrier C i) ^ C.α i)
  modπ : ∀ m : ℕ, (∀ s : S, ∃ x : R, ∃ y : S, Ideal.Quotient.mk _ s - ι x =
      Ideal.Quotient.mk _ ((∏ i, (@RelativeLogChart.coord Λ _ n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) ∧
    ∀ x : R, (∃ y : S, ι x = Ideal.Quotient.mk _ ((∏ i, (@RelativeLogChart.coord Λ _ n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) →
      ∃ z : R, x = πR ^ m * z
  modπb : ∀ m : ℕ, (∀ s : S, ∃ x : Rb, ∃ y : S, Ideal.Quotient.mk _ s - ιb x =
      Ideal.Quotient.mk _ ((∏ i, (@RelativeLogChart.coord Λ _ n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) ∧
    ∀ x : Rb, (∃ y : S, ιb x = Ideal.Quotient.mk _ ((∏ i, (@RelativeLogChart.coord Λ _ n S instCommRingCarrier C i) ^ C.α i) ^ m * y)) →
      ∃ z : Rb, x = πRb ^ m * z

attribute [instance] RelativeLogChartPair.instCommRingCarrier

end

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.TiltZariskiCharts
