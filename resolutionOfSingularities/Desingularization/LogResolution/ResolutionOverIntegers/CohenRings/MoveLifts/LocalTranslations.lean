import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.QuotientPMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w w'

section
variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

abbrev TorsorCoordRing (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : Type w :=
  Localization.Away ((∏ i ∈ C.xs, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e) :
    MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))

variable {p}

def IsReduction {r' : ℕ} (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (ξ : Fin n → O) (ξe : Fin r' → O) (ϖ : O)
    (ρ : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {ϖ}) : Prop :=
  (∀ s : S, ρ (algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : QuotientPMonomial p C) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) =
    Ideal.Quotient.mk _ (WittVector.constantCoeff (j s))) ∧
  (∀ i ∈ C.xs, ∃ l : O, l * WittVector.constantCoeff (j (C.coord i)) = ξ i ∧
    ρ (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) = Ideal.Quotient.mk _ l) ∧
  ∀ e, ρ (algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) =
    Ideal.Quotient.mk _ (ξe e)

structure LocalTranslation (p : ℕ) [Fact p.Prime] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' nB : ℕ) where
  h : MvPolynomial (Fin nB) (TorsorCoordRing p C r')
  h0 : MvPolynomial.constantCoeff h = 1
  tau : TorsorCoordRing p C r' →+* Localization.Away h

variable {nB r' : ℕ} {SB : Type w'} [CommRing SB]

structure BaseLogLift (p : ℕ) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (l : ℕ) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) where
  L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p CB C
  v : Fin l → S
  av : Fin l → Fin n → ℕ
  uv : Fin l → S
  uv_unit : ∀ a, IsUnit (uv a)
  hv : ∀ a, v a = (∏ i, C.coord i ^ av a i) * uv a

def IsMovePoint {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) {ϖ : O} (ρ : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {ϖ}) (β : Fin nB → O)
    (ρB : Localization.Away τL.h →+* O ⧸ Ideal.span {ϖ}) : Prop :=
  (∀ e, ρB (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) = ρ e) ∧ ∀ b, ρB (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) =
    Ideal.Quotient.mk _ (β b)
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {nB r' : ℕ} {SB : Type w'} [CommRing SB]

noncomputable abbrev structureMap {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) : TorsorCoordRing p C r' →+* Localization.Away τL.h :=
  (algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away τL.h)).comp MvPolynomial.C

noncomputable abbrev ofChartRing (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (s : S) : TorsorCoordRing p C r' :=
  algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : QuotientPMonomial p C) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))

noncomputable abbrev torsorCoord (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (i : Fin n) : TorsorCoordRing p C r' :=
  ofChartRing (p := p) (r' := r') C (C.coord i) * algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))

def IdentityOnZeroSection {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) : Prop :=
  ∀ ev : Localization.Away τL.h →+* TorsorCoordRing p C r', ev.comp (structureMap τL) = RingHom.id _ →
    (∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) = 0) →
    ev.comp τL.tau = RingHom.id _

def FixesTorsorCoords {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {l : ℕ} (B : BaseLogLift p CB l C) (τL : LocalTranslation p C r' nB) : Prop :=
  (∀ i ∈ C.xs, τL.tau (torsorCoord (p := p) (r' := r') C i) = structureMap τL (torsorCoord (p := p) (r' := r') C i)) ∧
    (∀ e, τL.tau (algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) =
      structureMap τL (algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) ∧
    ∀ sB : SB, τL.tau (ofChartRing (p := p) (r' := r') C (B.L.Φ sB)) = structureMap τL (ofChartRing (p := p) (r' := r') C (B.L.Φ sB))

def MoveIsPointWithReduction (V : PerfectCompleteValuation p O) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {l : ℕ} (B : BaseLogLift p CB l C) (N : ℕ)
    (τL : LocalTranslation p C r' nB) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (j : S →+* WittVector p O) (τ₀ ξ : Fin n → O) (ξe : Fin r' → O) (β : Fin nB → O)
    (ρ : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {admissibleMonomial C ξ}) (ρB : Localization.Away τL.h →+* O ⧸ Ideal.span {admissibleMonomial C ξ}),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsAdmissible V C τ₀ ξ → (∀ e, V.v (ξe e) = 1) → (∀ b, V.v (β b) ≤ 1) → IsReduction C j ξ ξe (admissibleMonomial C ξ) ρ →
    IsMovePoint τL ρ β ρB →
    ∀ jβ : SB →+* WittVector p O, IsMoveLift V CB N (j.comp B.L.Φ) β jβ → IsDistinguished V (jβ (CB.definingEquation p)) →
    ∃ (jQ : S →+* WittVector p O) (τQ : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jQ τQ ∧
      IsSimilar V CB N jβ (jQ.comp B.L.Φ) (fun a => j (B.v a)) (fun a => jQ (B.v a)) (V.v (∏ i, τ₀ i ^ C.α i)) ∧
      IsAdmissible V C τQ ξ ∧ IsReduction C jQ ξ ξe (admissibleMonomial C ξ) (ρB.comp τL.tau)

def AdditivityOnReductions (V : PerfectCompleteValuation p O) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (j : S →+* WittVector p O) (τ₀ ξ : Fin n → O) (ξe : Fin r' → O) (β β' : Fin nB → O)
    (ρ : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {admissibleMonomial C ξ}) (ρ₁ ρ₂ ρ₃ : Localization.Away τL.h →+* O ⧸ Ideal.span {admissibleMonomial C ξ}),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsAdmissible V C τ₀ ξ → (∀ e, V.v (ξe e) = 1) → (∀ b, V.v (β b) ≤ 1) → (∀ b, V.v (β' b) ≤ 1) →
    IsReduction C j ξ ξe (admissibleMonomial C ξ) ρ →
    IsMovePoint τL ρ β ρ₁ → IsMovePoint τL (ρ₁.comp τL.tau) β' ρ₂ → IsMovePoint τL ρ (β + β') ρ₃ →
    ρ₂.comp τL.tau = ρ₃.comp τL.tau

def AdditivityRing {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) : Prop :=
  ∀ (D : Type w) [CommRing D] (e₁ e₂ e₃ : Localization.Away τL.h →+* D),
    e₂.comp (structureMap τL) = e₁.comp (structureMap τL) → e₃.comp (structureMap τL) = e₁.comp τL.tau →
    (∀ b, e₂ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) =
      e₁ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) +
      e₃ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r')))) →
    e₃.comp τL.tau = e₂.comp τL.tau

set_option synthInstance.maxHeartbeats 80000 in
def ExistsNegInvolution {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) : Prop :=
  ∃ h₁ : MvPolynomial (Fin nB) (TorsorCoordRing p C r'), τL.h ∣ h₁ ∧ MvPolynomial.constantCoeff h₁ = 1 ∧
    ∃ (r : Localization.Away τL.h →+* Localization.Away h₁) (ι : Localization.Away h₁ →+* Localization.Away h₁),
      r.comp (algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away τL.h)) =
        algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away h₁) ∧
      (∀ e, ι (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) = r (τL.tau e)) ∧
      (∀ b, ι (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) =
        -algebraMap _ (Localization.Away h₁) (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) ∧
      ι.comp ι = RingHom.id _

def InvolutionOfAdditivity (p : ℕ) [Fact p.Prime] (n nB r' : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τL : LocalTranslation p C r' nB), IdentityOnZeroSection τL → AdditivityRing τL → ExistsNegInvolution τL

def FixesUnusedVars {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) : Prop :=
  ∀ i ∉ C.xs, τL.tau (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) =
    structureMap τL (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
