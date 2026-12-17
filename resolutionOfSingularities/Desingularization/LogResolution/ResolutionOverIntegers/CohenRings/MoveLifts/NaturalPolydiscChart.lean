import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AdditivityFromReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w w'

structure IsAdicCompletedAway {R : Type w} [CommRing R] (I : Ideal R) (g : R) {T : Type w'} [CommRing T] (φ : R →+* T) : Prop where
  unit : IsUnit (φ g)
  complete : IsAdicComplete (I.map φ) T
  surj : ∀ (M : ℕ) (a : T), ∃ (r : R) (k : ℕ), a * φ g ^ k - φ r ∈ I.map φ ^ M
  inj : ∀ (M : ℕ) (r : R), φ r ∈ I.map φ ^ M → ∃ k : ℕ, g ^ k * r ∈ I ^ M

section
variable (p : ℕ) [Fact p.Prime]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

noncomputable abbrev baseMonomialPow {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C) (N : ℕ) : S :=
  B.L.Φ (∏ i, CB.coord i ^ (N * CB.α i))

structure NaturalPolydiscAlgebra {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C) (N : ℕ) (S₁ : Type w)
    [CommRing S₁] where
  ι₁ : S →+* S₁
  bv : Fin nB → S₁
  fpair : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p (Fin.append (fun i => ι₁ (C.coord i)) bv)
  noeth : IsNoetherianRing S₁
  complete : IsAdicComplete (Ideal.span {(p : S₁), ι₁ C.monomial}) S₁
  c3 : ∀ (M : ℕ) (z : S₁), ∃ y : MvPolynomial (Fin nB) S,
    z - MvPolynomial.eval₂Hom ι₁ bv y ∈ Ideal.span {(p : S₁), ι₁ C.monomial} ^ M
  c3inj : ∀ (M : ℕ) (y : MvPolynomial (Fin nB) S),
    MvPolynomial.eval₂Hom ι₁ bv y ∈ Ideal.span {(p : S₁), ι₁ C.monomial} ^ M →
    y ∈ Ideal.span {(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial} ^ M
  ψ : SB →+* S₁
  hψ : ∀ i, ψ (CB.coord i) = ι₁ (B.L.Φ (CB.coord i)) + ι₁ (B.L.Φ (CB.logFactor i)) * ι₁ (baseMonomialPow p B N) * bv i
  hψΦ : ∀ sB, ψ sB - ι₁ (B.L.Φ sB) ∈ Ideal.span (Set.range fun i => ι₁ (baseMonomialPow p B N) * bv i)
  FFn : S₁
  exists_isUnit_baseMap_eq_mul : ∃ v₀ : S₁, IsUnit v₀ ∧ ψ (CB.definingEquation p) = v₀ * FFn
  hFFmod : FFn - ι₁ (C.definingEquation p) ∈
    Ideal.span (Set.range fun i => ι₁ (∏ k, C.coord k ^ C.α k) * ι₁ (baseMonomialPow p B N) * bv i)

noncomputable def adicIdeal {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ}
    {S₁ : Type w} [CommRing S₁] (G : NaturalPolydiscAlgebra p B N S₁) : Ideal (S₁ ⧸ Ideal.span {G.FFn}) :=
  Ideal.span {(p : S₁ ⧸ Ideal.span {G.FFn}), Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ C.monomial)}

structure NaturalPolydiscChart {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁]
    extends NaturalPolydiscAlgebra p B N S₁ where
  g : S₁
  O' : Type w
  [instCommRingTarget : CommRing O']
  φ : S₁ ⧸ Ideal.span {FFn} →+* O'
  loc : IsAdicCompletedAway (adicIdeal p toNaturalPolydiscAlgebra) (Ideal.Quotient.mk (Ideal.span {FFn}) g) φ
  tS : S →+* O'
  lift_equation : tS (C.definingEquation p) = 0
  htΦ : ∀ sB, tS (B.L.Φ sB) = φ (Ideal.Quotient.mk (Ideal.span {FFn}) (ψ sB))
  htv : ∀ a, tS (B.v a) = φ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ (B.v a)))
  u : Fin n → O'
  hu : ∀ i ∈ C.xs, IsUnit (u i) ∧ tS (C.coord i) = φ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ (C.coord i))) * u i
  e : O' →+* S ⧸ Ideal.span {C.definingEquation p}
  he_s : ∀ s, e (φ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ s))) = Ideal.Quotient.mk _ s
  he_b : ∀ i, e (φ (Ideal.Quotient.mk (Ideal.span {FFn}) (bv i))) = 0
  he_t : ∀ s, e (tS s) = Ideal.Quotient.mk _ s
  he_u : ∀ i ∈ C.xs, e (u i) = 1
  h₀ : MvPolynomial (Fin nB) (QuotientPMonomial p C)
  h₀0 : MvPolynomial.constantCoeff h₀ = 1
  modπ : O' ⧸ Ideal.span {φ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ (∏ k, C.coord k ^ C.α k)))} ≃+* Localization.Away h₀
  hmod_s : ∀ s, modπ (Ideal.Quotient.mk _ (φ (Ideal.Quotient.mk (Ideal.span {FFn}) (ι₁ s)))) =
    algebraMap (MvPolynomial (Fin nB) (QuotientPMonomial p C)) _ (MvPolynomial.C (Ideal.Quotient.mk _ s : QuotientPMonomial p C))
  hmod_b : ∀ i, modπ (Ideal.Quotient.mk _ (φ (Ideal.Quotient.mk (Ideal.span {FFn}) (bv i)))) =
    algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin nB) (QuotientPMonomial p C))

attribute [instance] NaturalPolydiscChart.instCommRingTarget
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

def HasPointLifts (V : PerfectCompleteValuation p O) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w}
    [CommRing S₁] (G : NaturalPolydiscChart p B N S₁) : Prop :=
  MonicPolynomialsHaveRoots V → 1 ≤ N → ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O) (β : Fin nB → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) → (∀ b, V.v (β b) ≤ 1) →
    ∃ J : S₁ →+* WittVector p O, J.comp G.ι₁ = j ∧ (∀ b, J (G.bv b) = WittVector.teichmuller p (β b)) ∧
      IsDistinguished V (J G.FFn) ∧ IsMoveLift V CB N (j.comp B.L.Φ) β (J.comp G.ψ)

def IsTauOfNaturalChart {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]
    (G : NaturalPolydiscChart p B N S₁) {r' : ℕ} (τL : LocalTranslation p C r' nB) : Prop :=
  τL.h = MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')) G.h₀ ∧
      ∀ (D : Type w) [CommRing D] (ev : Localization.Away τL.h →+* D) (ev₀ : Localization.Away G.h₀ →+* D),
        (∀ z : MvPolynomial (Fin nB) (QuotientPMonomial p C), ev (algebraMap _ _ (MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')) z)) =
          ev₀ (algebraMap _ _ z)) →
        (∀ s, ev (τL.tau (ofChartRing (p := p) (r' := r') C s)) = ev₀ (G.modπ (Ideal.Quotient.mk _ (G.tS s)))) ∧
        (∀ i ∈ C.xs, ev (τL.tau (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) *
          ev₀ (G.modπ (Ideal.Quotient.mk _ (G.u i))) =
          ev (structureMap τL (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))))

def IsRigidAt (V : PerfectCompleteValuation p O) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C) (N : ℕ) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (j₁ j₂ : S →+* WittVector p O) (τ₁ τ₂ : Fin n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j₁ τ₁ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j₂ τ₂ → IsDistinguished V (j₁ (C.definingEquation p)) → IsDistinguished V (j₂ (C.definingEquation p)) →
    IsSimilar V CB N (j₁.comp B.L.Φ) (j₂.comp B.L.Φ) (fun a => j₁ (B.v a)) (fun a => j₂ (B.v a)) (V.v (∏ i, τ₁ i ^ C.α i)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j₁ j₂ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j₁ j₂ ≤ V.v (∏ i, τ₁ i ^ C.α i)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
