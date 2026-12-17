import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w w'

section
variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

abbrev SpecialFiberRing (C : LogChart n S) : Type w := S ⧸ Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i}

abbrev TorsorLaurentRing (C : LogChart n S) (r' : ℕ) : Type w :=
  Localization.Away ((∏ i ∈ C.xs, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e) :
    MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))

variable {p}

def IsReduction {r' : ℕ} (C : LogChart n S) (j : S →+* WittVector p O) (ξ : Fin n → O) (ξe : Fin r' → O) (ϖ : O)
    (ρ : TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {ϖ}) : Prop :=
  (∀ s : S, ρ (algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : SpecialFiberRing p C) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))) =
    Ideal.Quotient.mk _ (WittVector.constantCoeff (j s))) ∧
  (∀ i ∈ C.xs, ∃ l : O, l * WittVector.constantCoeff (j (C.coord i)) = ξ i ∧
    ρ (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))) = Ideal.Quotient.mk _ l) ∧
  ∀ e, ρ (algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))) =
    Ideal.Quotient.mk _ (ξe e)

structure LocalTorsorMap (p : ℕ) [Fact p.Prime] (C : LogChart n S) (r' nB : ℕ) where
  h : MvPolynomial (Fin nB) (TorsorLaurentRing p C r')
  h0 : MvPolynomial.constantCoeff h = 1
  tau : TorsorLaurentRing p C r' →+* Localization.Away h

variable {nB r' : ℕ} {SB : Type w'} [CommRing SB]

structure BaseChartLift (p : ℕ) (CB : LogChart nB SB) (l : ℕ) (C : LogChart n S) where
  L : LogChartHom p CB C
  v : Fin l → S
  av : Fin l → Fin n → ℕ
  uv : Fin l → S
  uv_unit : ∀ a, IsUnit (uv a)
  hv : ∀ a, v a = (∏ i, C.coord i ^ av a i) * uv a

def IsBasicOpenPointOver {C : LogChart n S} (τL : LocalTorsorMap p C r' nB) {ϖ : O} (ρ : TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {ϖ}) (β : Fin nB → O)
    (ρB : Localization.Away τL.h →+* O ⧸ Ideal.span {ϖ}) : Prop :=
  (∀ e, ρB (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) = ρ e) ∧ ∀ b, ρB (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) =
    Ideal.Quotient.mk _ (β b)
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {nB r' : ℕ} {SB : Type w'} [CommRing SB]

noncomputable abbrev toBasicOpen {C : LogChart n S} (τL : LocalTorsorMap p C r' nB) : TorsorLaurentRing p C r' →+* Localization.Away τL.h :=
  (algebraMap (MvPolynomial (Fin nB) (TorsorLaurentRing p C r')) (Localization.Away τL.h)).comp MvPolynomial.C

noncomputable abbrev ofChartRing (C : LogChart n S) (s : S) : TorsorLaurentRing p C r' :=
  algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : SpecialFiberRing p C) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))

noncomputable abbrev torsorCoord (C : LogChart n S) (i : Fin n) : TorsorLaurentRing p C r' :=
  ofChartRing (p := p) (r' := r') C (C.coord i) * algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))

def IsIdOnZeroSection {C : LogChart n S} (τL : LocalTorsorMap p C r' nB) : Prop :=
  ∀ ev : Localization.Away τL.h →+* TorsorLaurentRing p C r', ev.comp (toBasicOpen τL) = RingHom.id _ →
    (∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) = 0) →
    ev.comp τL.tau = RingHom.id _

def FixesTorsorCoordsAndBase {C : LogChart n S} {CB : LogChart nB SB} {l : ℕ} (B : BaseChartLift p CB l C) (τL : LocalTorsorMap p C r' nB) : Prop :=
  (∀ i ∈ C.xs, τL.tau (torsorCoord (p := p) (r' := r') C i) = toBasicOpen τL (torsorCoord (p := p) (r' := r') C i)) ∧
    (∀ e, τL.tau (algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))) =
      toBasicOpen τL (algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C)))) ∧
    ∀ sB : SB, τL.tau (ofChartRing (p := p) (r' := r') C (B.L.Φ sB)) = toBasicOpen τL (ofChartRing (p := p) (r' := r') C (B.L.Φ sB))

def TransportsPoints (V : PerfectCompleteValuation p O) {C : LogChart n S} {CB : LogChart nB SB} {l : ℕ} (B : BaseChartLift p CB l C) (N : ℕ)
    (τL : LocalTorsorMap p C r' nB) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (j : S →+* WittVector p O) (τ₀ ξ : Fin n → O) (ξe : Fin r' → O) (β : Fin nB → O)
    (ρ : TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {logMonomial C ξ}) (ρB : Localization.Away τL.h →+* O ⧸ Ideal.span {logMonomial C ξ}),
    IsPointLift V C j τ₀ → IsAdmissible V C τ₀ ξ → (∀ e, V.v (ξe e) = 1) → (∀ b, V.v (β b) ≤ 1) → IsReduction C j ξ ξe (logMonomial C ξ) ρ →
    IsBasicOpenPointOver τL ρ β ρB →
    ∀ jβ : SB →+* WittVector p O, IsMoveLift V CB N (j.comp B.L.Φ) β jβ → IsDistinguished V (jβ (CB.equation p)) →
    ∃ (jQ : S →+* WittVector p O) (τQ : Fin n → O), IsPointLift V C jQ τQ ∧
      IsNear V CB N jβ (jQ.comp B.L.Φ) (fun a => j (B.v a)) (fun a => jQ (B.v a)) (V.v (∏ i, τ₀ i ^ C.α i)) ∧
      IsAdmissible V C τQ ξ ∧ IsReduction C jQ ξ ξe (logMonomial C ξ) (ρB.comp τL.tau)

def AdditivityRing {C : LogChart n S} (τL : LocalTorsorMap p C r' nB) : Prop :=
  ∀ (D : Type w) [CommRing D] (e₁ e₂ e₃ : Localization.Away τL.h →+* D),
    e₂.comp (toBasicOpen τL) = e₁.comp (toBasicOpen τL) → e₃.comp (toBasicOpen τL) = e₁.comp τL.tau →
    (∀ b, e₂ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) =
      e₁ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) +
      e₃ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorLaurentRing p C r')))) →
    e₃.comp τL.tau = e₂.comp τL.tau

def HasInvolution {C : LogChart n S} (τL : LocalTorsorMap p C r' nB) : Prop :=
  ∃ h₁ : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'), τL.h ∣ h₁ ∧ MvPolynomial.constantCoeff h₁ = 1 ∧
    ∃ (r : Localization.Away τL.h →+* Localization.Away h₁) (ι : Localization.Away h₁ →+* Localization.Away h₁),
      r.comp (algebraMap (MvPolynomial (Fin nB) (TorsorLaurentRing p C r')) (Localization.Away τL.h)) =
        algebraMap (MvPolynomial (Fin nB) (TorsorLaurentRing p C r')) (Localization.Away h₁) ∧
      (∀ e, ι (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) = r (τL.tau e)) ∧
      (∀ b, ι (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) =
        -algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (TorsorLaurentRing p C r'))) ∧
      ι.comp ι = RingHom.id _

def FixesUnusedVars {C : LogChart n S} (τL : LocalTorsorMap p C r' nB) : Prop :=
  ∀ i ∉ C.xs, τL.tau (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C))) =
    toBasicOpen τL (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (SpecialFiberRing p C)))

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
