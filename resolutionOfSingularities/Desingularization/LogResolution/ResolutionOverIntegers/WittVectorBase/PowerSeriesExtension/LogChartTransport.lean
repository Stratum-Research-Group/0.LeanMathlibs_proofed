import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.RelativeBalls.ZariskiBoundaryChart
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.RelativeBalls.RelativeZariskiBoundaryChart
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.RelativeLogChartPairs.TiltLogChartPair
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
universe u u_1 u_2 u_3

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.ChartBaseTransport

theorem formallyEtale_ringEquiv {S : Type u_1} {S' : Type u_2} [CommRing S] [CommRing S'] (e : S ≃+* S') :
    RingHom.FormallyEtale (e : S →+* S') := by
  letI : Algebra S S' := (e : S →+* S').toAlgebra
  exact Algebra.FormallyEtale.of_equiv (R := S) (A := S) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))

theorem essFiniteType_ringEquiv {S : Type u_1} {S' : Type u_2} [CommRing S] [CommRing S'] (e : S ≃+* S') :
    RingHom.EssFiniteType (e : S →+* S') :=
  (RingHom.FiniteType.of_surjective _ e.surjective).essFiniteType

theorem essFiniteType_comp {R : Type u_1} {S : Type u_2} {T : Type u_3} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} :
    f.EssFiniteType → g.EssFiniteType → (g.comp f).EssFiniteType :=
  RingHom.EssFiniteType.comp

noncomputable def transportBase {Λ Λ' : Type u} [CommRing Λ] [CommRing Λ'] {n : ℕ} {S : Type u} [CommRing S]
    (e : Λ ≃+* Λ') (C : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RelativeLogChart Λ' n S) : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RelativeLogChart Λ n S :=
  ⟨C.xs, C.τ.comp (MvPolynomial.mapEquiv (Fin n) e : MvPolynomial (Fin n) Λ →+* MvPolynomial (Fin n) Λ'),
    RingHom.FormallyEtale.comp (formallyEtale_ringEquiv _) C.etale, essFiniteType_comp (essFiniteType_ringEquiv _) C.eft, C.α, C.α_pos, C.α_zero, C.g⟩

theorem transportBase_logCoords {Λ Λ' : Type u} [CommRing Λ] [CommRing Λ'] {n : ℕ} {S : Type u} [CommRing S]
    (e : Λ ≃+* Λ') (C : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RelativeLogChart Λ' n S) : (transportBase e C).xs = C.xs :=
  rfl

theorem transportBase_exponent {Λ Λ' : Type u} [CommRing Λ] [CommRing Λ'] {n : ℕ} {S : Type u} [CommRing S]
    (e : Λ ≃+* Λ') (C : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RelativeLogChart Λ' n S) : (transportBase e C).α = C.α :=
  rfl

theorem transportBase_cofactor {Λ Λ' : Type u} [CommRing Λ] [CommRing Λ'] {n : ℕ} {S : Type u} [CommRing S]
    (e : Λ ≃+* Λ') (C : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RelativeLogChart Λ' n S) : (transportBase e C).g = C.g :=
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.ChartBaseTransport
