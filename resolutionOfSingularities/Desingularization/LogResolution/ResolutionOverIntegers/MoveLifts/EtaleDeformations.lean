import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.EssentialFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w w'

section
variable (p : ℕ) [Fact p.Prime]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

noncomputable abbrev baseMonomialPow {C : LogChart n S} {CB : LogChart nB SB} (B : BaseChartLift p CB l C) (N : ℕ) : S :=
  B.L.Φ (∏ i, CB.coord i ^ (N * CB.α i))

structure EtaleDeformationData {C : LogChart n S} {CB : LogChart nB SB} (B : BaseChartLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁] where
  ι₁ : S →+* S₁
  bv : Fin nB → S₁
  etale : (MvPolynomial.eval₂Hom ι₁ bv : MvPolynomial (Fin nB) S →+* S₁).FormallyEtale
  eft : (MvPolynomial.eval₂Hom ι₁ bv : MvPolynomial (Fin nB) S →+* S₁).EssFiniteType
  c3 : ∀ z : S₁, ∃ y : MvPolynomial (Fin nB) S,
    z - MvPolynomial.eval₂Hom ι₁ bv y ∈ Ideal.span (Set.range fun i => ι₁ (baseMonomialPow p B N) * bv i)
  r : S₁ →+* MvPolynomial (Fin nB) S ⧸
    Ideal.span (Set.range fun i => MvPolynomial.C (baseMonomialPow p B N) * (MvPolynomial.X i : MvPolynomial (Fin nB) S))
  hr : r.comp (MvPolynomial.eval₂Hom ι₁ bv) = Ideal.Quotient.mk _
  ψ : SB →+* S₁
  hrψ : ∀ sB, r (ψ sB) = Ideal.Quotient.mk _ (MvPolynomial.C (B.L.Φ sB))
  hψ : ∀ i, ψ (CB.coord i) = ι₁ (B.L.Φ (CB.coord i)) + ι₁ (B.L.Φ (CB.logCoordOrOne i)) * ι₁ (baseMonomialPow p B N) * bv i
  hψΦ : ∀ sB, ψ sB - ι₁ (B.L.Φ sB) ∈ Ideal.span (Set.range fun i => ι₁ (baseMonomialPow p B N) * bv i)
  FFn : S₁
  baseEquation_eq_unit_mul : ∃ v₀ : S₁, IsUnit v₀ ∧ ψ (CB.equation p) = v₀ * FFn
  hFFmod : FFn - ι₁ (C.equation p) ∈
    Ideal.span (Set.range fun i => ι₁ (∏ k, C.coord k ^ C.α k) * ι₁ (baseMonomialPow p B N) * bv i)

structure DeformationData {C : LogChart n S} {CB : LogChart nB SB} (B : BaseChartLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁]
    extends EtaleDeformationData p B N S₁ where
  g : S₁
  tS : S →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {FFn}) g)
  liftHom_equation : tS (C.equation p) = 0
  htΦ : ∀ sB, tS (B.L.Φ sB) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {FFn}) (ψ sB))
  htv : ∀ a, tS (B.v a) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ (B.v a)))
  u : Fin n → Localization.Away (Ideal.Quotient.mk (Ideal.span {FFn}) g)
  hu : ∀ i ∈ C.xs, IsUnit (u i) ∧ tS (C.coord i) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ (C.coord i))) * u i
  e : Localization.Away (Ideal.Quotient.mk (Ideal.span {FFn}) g) →+* S ⧸ Ideal.span {C.equation p}
  he_s : ∀ s, e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ s))) = Ideal.Quotient.mk _ s
  he_b : ∀ i, e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {FFn}) (bv i))) = 0
  he_t : ∀ s, e (tS s) = Ideal.Quotient.mk _ s
  he_u : ∀ i ∈ C.xs, e (u i) = 1
  h₀ : MvPolynomial (Fin nB) (SpecialFiberRing p C)
  h₀0 : MvPolynomial.constantCoeff h₀ = 1
  modπ : Localization.Away (Ideal.Quotient.mk (Ideal.span {FFn}) g) ⧸
      Ideal.span {(algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {FFn}) g))
        (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ (∏ k, C.coord k ^ C.α k))))} ≃+* Localization.Away h₀
  hmod_s : ∀ s, modπ (Ideal.Quotient.mk _ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ s)))) =
    algebraMap (MvPolynomial (Fin nB) (SpecialFiberRing p C)) _ (MvPolynomial.C (Ideal.Quotient.mk _ s : SpecialFiberRing p C))
  hmod_b : ∀ i, modπ (Ideal.Quotient.mk _ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {FFn}) (bv i)))) =
    algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin nB) (SpecialFiberRing p C))
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

def IsTorsorMapOfDeformation {C : LogChart n S} {CB : LogChart nB SB} {B : BaseChartLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]
    (G : DeformationData p B N S₁) {r' : ℕ} (τL : LocalTorsorMap p C r' nB) : Prop :=
  τL.h = MvPolynomial.map (algebraMap (SpecialFiberRing p C) (TorsorLaurentRing p C r')) G.h₀ ∧
      ∀ (D : Type w) [CommRing D] (ev : Localization.Away τL.h →+* D) (ev₀ : Localization.Away G.h₀ →+* D),
        (∀ z : MvPolynomial (Fin nB) (SpecialFiberRing p C), ev (algebraMap _ _ (MvPolynomial.map (algebraMap (SpecialFiberRing p C) (TorsorLaurentRing p C r')) z)) =
          ev₀ (algebraMap _ _ z)) →
        (∀ s, ev (τL.tau (ofChartRing (p := p) (r' := r') C s)) = ev₀ (G.modπ (Ideal.Quotient.mk _ (G.tS s)))) ∧
        (∀ i ∈ C.xs, ev (τL.tau (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C)))) *
          ev₀ (G.modπ (Ideal.Quotient.mk _ (G.u i))) =
          ev (toBasicOpen τL (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C)))))

def IsRigidOverBase (V : PerfectCompleteValuation p O) {C : LogChart n S} {CB : LogChart nB SB} (B : BaseChartLift p CB l C) (N : ℕ) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (j₁ j₂ : S →+* WittVector p O) (τ₁ τ₂ : Fin n → O),
    IsPointLift V C j₁ τ₁ → IsPointLift V C j₂ τ₂ → IsDistinguished V (j₁ (C.equation p)) → IsDistinguished V (j₂ (C.equation p)) →
    IsNear V CB N (j₁.comp B.L.Φ) (j₂.comp B.L.Φ) (fun a => j₁ (B.v a)) (fun a => j₂ (B.v a)) (V.v (∏ i, τ₁ i ^ C.α i)) →
    HasSameCenter V j₁ j₂ ∧ chartDist V C j₁ j₂ ≤ V.v (∏ i, τ₁ i ^ C.α i)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
