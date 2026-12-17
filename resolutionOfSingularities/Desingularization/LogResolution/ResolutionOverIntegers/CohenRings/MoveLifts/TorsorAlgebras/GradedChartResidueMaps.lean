import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousInvolutionAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.EvaluationModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

def IsExtendWeight (j r : ℕ) (wS : (Fin j → ℤ) →+ (Fin (j + r) → ℤ)) : Prop := ∀ l, wS l = extendWeight j r l

def DenominatorsHaveSameWeight {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {Λ kb : Type u}
    [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV]
    {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j} {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek) : Prop :=
  ∃ lg, (CD.g : TD.Kh) ∈ TD.T.F.G.pc lg ∧ (CD.hb : TD.Kb) ∈ TD.T.Fb.G.pc lg

def ChartResidueMapIsGraded {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Λ kb : Type u)
    [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek)
    (𝒜 : (Fin j → ℤ) → AddSubgroup CD.zc.S) (wS : (Fin j → ℤ) →+ (Fin (j + TD.r) → ℤ))
    (wL : ↥CD.P.J ⊕ Fin CD.P.numUnmatched → (Fin (j + TD.r) → ℤ)), IsExtendWeight j TD.r wS →
    (∀ l s, s ∈ 𝒜 l → s ∈ homogeneousModPMonomial FV.G CD.zc l) →
    (∀ i (hi : i ∈ CD.P.I), ((CD.P.lam i : CD.D.R) : TD.Kh) ∈ TD.T.F.G.pc (wL (Sum.inl (CD.P.μ ⟨i, hi⟩)))) →
    (∀ i (hi : i ∉ CD.P.I), wL (Sum.inr (Fintype.equivFin _ ⟨i, hi⟩)) = torusWeight j TD.r i) → DenominatorsHaveSameWeight CD →
    ∀ w, ∀ x ∈ weightSubgroup p CD.zc.C CD.P.J CD.P.numUnmatched 𝒜 wS wL w,
      ∃ xb : CD.D.Rb, (xb : TD.Kb) ∈ TD.T.Fb.G.pc w ∧ CD.q x = Ideal.Quotient.mk _ xb

def EvalTauIsGraded : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (E : Type u) [CommRing E] (N1 nB : ℕ) (W : Type) [AddCommGroup W]
  (pc : W → Set Rb) (pcE : W → Set E) (wβ : Fin N1 → W) (q : E →+* Rb ⧸ Ideal.span {πb})
  (bP : Fin nB → MvPolynomial (Fin N1) Rb) (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1) (τ : ZeroSectionNbhdMap E nB)
  (h' : MvPolynomial (Fin nB) E) (H₁ : MvPolynomial (Fin N1) Rb) (sb : Localization.Away τ.h →+* AwayModUniformizer πb H₁),
  IsEvalModUniformizer πb q bP ε → IsGradingBySubsets pc → IsGradingBySubsets pcE →
  (∀ w, ∀ x ∈ pcE w, ∃ xb ∈ pc w, q x = Ideal.Quotient.mk _ xb) → (∀ c, IsHomogeneousOfWeight pc wβ 0 (bP c)) →
  (∀ d, h'.coeff d ∈ pcE 0) → Ideal.Quotient.mk _ H₁ = ε (τ.h * h') →
  (∀ w, ∀ x ∈ pcE w, ∃ (k : ℕ) (Nn : MvPolynomial (Fin nB) E), (∀ d, Nn.coeff d ∈ pcE w) ∧
    τ.tau x * algebraMap _ _ τ.h ^ k = algebraMap _ _ Nn) →
  (∀ (z : MvPolynomial (Fin nB) E) (P : MvPolynomial (Fin N1) Rb), ε z = Ideal.Quotient.mk _ P →
    sb (algebraMap _ _ z) = Ideal.Quotient.mk _ (algebraMap _ _ P)) →
  ∀ w, ∀ x ∈ pcE w, ∃ (k : ℕ) (P : MvPolynomial (Fin N1) Rb), IsHomogeneousOfWeight pc wβ w P ∧
    sb (τ.tau x) * Ideal.Quotient.mk _ (algebraMap _ _ H₁) ^ k = Ideal.Quotient.mk _ (algebraMap _ _ P)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
