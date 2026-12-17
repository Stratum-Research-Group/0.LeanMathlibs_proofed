import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartsOfBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.EvaluationModUniformizer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood (ZeroSectionNbhdMap)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas (MvPolynomialModUniformizer AwayModUniformizer IsHomogeneousOfWeight IsGradingBySubsets IsEvalModUniformizer IsBaseMapModUniformizer)

section
variable {Rb : Type u} [CommRing Rb] (πb : Rb) {E : Type u} [CommRing E] {N1 nB : ℕ}

def ExistsSignInvolution (τ : ZeroSectionNbhdMap E nB) (h' : MvPolynomial (Fin nB) E) : Prop :=
  ∃ (r : Localization.Away τ.h →+* Localization.Away (τ.h * h'))
      (i : Localization.Away (τ.h * h') →+* Localization.Away (τ.h * h')),
      r.comp (algebraMap (MvPolynomial (Fin nB) E) (Localization.Away τ.h)) =
        algebraMap (MvPolynomial (Fin nB) E) (Localization.Away (τ.h * h')) ∧
      (∀ e, i (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) E)) = r (τ.tau e)) ∧
      (∀ c, i (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) E)) =
        -algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) E)) ∧ i.comp i = RingHom.id _

def IsGradedSectionPair (bP : Fin nB → MvPolynomial (Fin N1) Rb) (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1) (τ : ZeroSectionNbhdMap E nB)
    (H : MvPolynomial (Fin N1) Rb) (s : E →+* AwayModUniformizer πb H) (sb sb' : Localization.Away τ.h →+* AwayModUniformizer πb H) : Prop :=
  sb.comp τ.baseMap = s ∧ (∀ c, sb (τ.fiberCoord c) = Ideal.Quotient.mk _ (algebraMap _ _ (bP c))) ∧
    (∀ (z : MvPolynomial (Fin nB) E) (P : MvPolynomial (Fin N1) Rb), ε z = Ideal.Quotient.mk _ P →
      sb (algebraMap _ _ z) = Ideal.Quotient.mk _ (algebraMap _ _ P)) ∧
    sb'.comp τ.baseMap = sb.comp τ.tau ∧ (∀ c, sb' (τ.fiberCoord c) = -sb (τ.fiberCoord c)) ∧ sb'.comp τ.tau = s

structure GradedSectionHypotheses {W : Type} [AddCommGroup W] (pc : W → Set Rb) (pcE : W → Set E) (wβ : Fin N1 → W)
    (q : E →+* Rb ⧸ Ideal.span {πb}) (bP : Fin nB → MvPolynomial (Fin N1) Rb) (τ : ZeroSectionNbhdMap E nB)
    (h' : MvPolynomial (Fin nB) E) : Prop where
  pcOK : IsGradingBySubsets pc
  pcEOK : IsGradingBySubsets pcE
  hq : ∀ w, ∀ x ∈ pcE w, ∃ xb ∈ pc w, q x = Ideal.Quotient.mk _ xb
  hbP : ∀ c, (bP c).IsHomogeneous 1 ∧ IsHomogeneousOfWeight pc wβ 0 (bP c)
  hh : ∀ d, τ.h.coeff d ∈ pcE 0
  htau : ∀ w, ∀ x ∈ pcE w, ∃ (k : ℕ) (Nn : MvPolynomial (Fin nB) E), (∀ d, Nn.coeff d ∈ pcE w) ∧
    τ.tau x * algebraMap _ _ τ.h ^ k = algebraMap _ _ Nn
  h'cc : MvPolynomial.constantCoeff h' = 1
  h'w : ∀ d, h'.coeff d ∈ pcE 0
  inv : ExistsSignInvolution τ h'
end

noncomputable def evalPoly {kb Kb KY : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY] {N1 : ℕ}
    (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) {Rb : Subalgebra kb Kb} (P : MvPolynomial (Fin N1) Rb) : KY :=
  MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) P)

def ExistsGradedSectionOnAway : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (E : Type u) [CommRing E] (N1 nB M : ℕ) (W : Type)
  [AddCommGroup W] (pc : W → Set Rb) (pcE : W → Set E) (wβ : Fin N1 → W) (q : E →+* Rb ⧸ Ideal.span {πb})
  (bP : Fin nB → MvPolynomial (Fin N1) Rb) (τ : ZeroSectionNbhdMap E nB) (h' : MvPolynomial (Fin nB) E) (wθ : Fin M → W)
  (th : Fin M → E), GradedSectionHypotheses πb pc pcE wβ q bP τ h' → (∀ m, th m ∈ pcE (wθ m)) →
  ∃ (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1) (H₁ : MvPolynomial (Fin N1) Rb) (s : E →+* AwayModUniformizer πb H₁)
    (sb sb' : Localization.Away τ.h →+* AwayModUniformizer πb H₁) (θB : Fin M → Localization.Away H₁),
    IsEvalModUniformizer πb q bP ε ∧ Ideal.Quotient.mk _ H₁ = ε (τ.h * h') ∧ MvPolynomial.constantCoeff H₁ = 1 ∧ IsHomogeneousOfWeight pc wβ 0 H₁ ∧
    IsBaseMapModUniformizer πb H₁ q s ∧ IsGradedSectionPair πb bP ε τ H₁ s sb sb' ∧
    ∀ m, Ideal.Quotient.mk _ (θB m) = sb (τ.tau (th m)) ∧
      ∃ (k : ℕ) (P : MvPolynomial (Fin N1) Rb), IsHomogeneousOfWeight pc wβ (wθ m) P ∧ θB m * algebraMap _ _ H₁ ^ k = algebraMap _ _ P

def ExistsGradedSectionOnAwayMul : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (E : Type u) [CommRing E] (N1 nB M : ℕ) (W : Type)
  [AddCommGroup W] (pc : W → Set Rb) (pcE : W → Set E) (wβ : Fin N1 → W) (q : E →+* Rb ⧸ Ideal.span {πb})
  (bP : Fin nB → MvPolynomial (Fin N1) Rb) (τ : ZeroSectionNbhdMap E nB) (h' : MvPolynomial (Fin nB) E) (th : Fin M → E)
  (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1) (H₁ F : MvPolynomial (Fin N1) Rb) (k : ℕ) (f : Localization.Away H₁)
  (s₁ : E →+* AwayModUniformizer πb H₁) (sb₁ sb₁' : Localization.Away τ.h →+* AwayModUniformizer πb H₁) (θB₁ : Fin M → Localization.Away H₁),
  GradedSectionHypotheses πb pc pcE wβ q bP τ h' → IsEvalModUniformizer πb q bP ε → Ideal.Quotient.mk _ H₁ = ε (τ.h * h') →
  MvPolynomial.constantCoeff H₁ = 1 → IsHomogeneousOfWeight pc wβ 0 H₁ → IsBaseMapModUniformizer πb H₁ q s₁ → IsGradedSectionPair πb bP ε τ H₁ s₁ sb₁ sb₁' →
  (∀ m, Ideal.Quotient.mk _ (θB₁ m) = sb₁ (τ.tau (th m))) → IsHomogeneousOfWeight pc wβ 0 F → f * algebraMap _ _ H₁ ^ k = algebraMap _ _ F →
  f - 1 ∈ Ideal.span {algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H₁) (MvPolynomial.C πb)} →
  IsHomogeneousOfWeight pc wβ 0 (H₁ * F) ∧ (∃ c, MvPolynomial.constantCoeff (H₁ * F) = 1 + πb * c) ∧
  ∃ (s : E →+* AwayModUniformizer πb (H₁ * F)) (sb sb' : Localization.Away τ.h →+* AwayModUniformizer πb (H₁ * F))
    (θB : Fin M → Localization.Away (H₁ * F)),
    IsBaseMapModUniformizer πb (H₁ * F) q s ∧ IsGradedSectionPair πb bP ε τ (H₁ * F) s sb sb' ∧
    ∀ m, Ideal.Quotient.mk _ (θB m) = sb (τ.tau (th m)) ∧
      ∀ (j : ℕ) (P : MvPolynomial (Fin N1) Rb), θB₁ m * algebraMap _ _ H₁ ^ j = algebraMap _ _ P →
        θB m * algebraMap _ _ (H₁ * F) ^ j = algebraMap _ _ (P * F ^ j)

def AwayEquivProductChart : Prop := ∀ (kb Kb KY : Type u) [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY] (N1 : ℕ)
  (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) (Rb : Subalgebra kb Kb) (H : MvPolynomial (Fin N1) Rb) (πb : Rb),
  AlgebraicIndependent ib.fieldRange β → H ≠ 0 →
  ∃ (πA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H))
    (Ψ : Localization.Away H →+* Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H))
    (Φ : AwayModUniformizer πb H →+* Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H) ⧸ Ideal.span {πA}),
    (πA : KY) = ib (πb : Kb) ∧ Function.Bijective Ψ ∧
    (∀ P : MvPolynomial (Fin N1) Rb, (Ψ (algebraMap _ _ P) : KY) = evalPoly ib β P) ∧
    ∀ x, Φ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Ψ x)

def FormallyUnramifiedOfAwayProductChart : Prop := ∀ (kb Kb KY : Type u) [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY] (N1 : ℕ)
  (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) (Rb : Subalgebra kb Kb) (H₁ F : MvPolynomial (Fin N1) Rb) (k : ℕ)
  (f : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H₁)) {σ : Type} [Fintype σ]
  (z₁ : σ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H₁))
  (z : σ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β (H₁ * F))),
  AlgebraicIndependent ib.fieldRange β → H₁ * F ≠ 0 →
  (f : KY) * evalPoly ib β H₁ ^ k = evalPoly ib β F →
  (∀ a, (z₁ a : KY) = z a) →
  ((algebraMap _ (Localization.Away f)).comp (MvPolynomial.aeval (R := ℤ) z₁).toRingHom).FormallyUnramified →
  (MvPolynomial.aeval (R := ℤ) z).toRingHom.FormallyUnramified

def ProductChartIsFGWithFractionField : Prop := ∀ (kb Kb KY : Type u) [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY] (N1 : ℕ)
  (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) (Rb : Subalgebra kb Kb) (h : KY),
  Rb.FG → (∀ x : Kb, ∃ a ∈ Rb, ∃ b ∈ Rb, b ≠ 0 ∧ x = a / b) →
  IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤ →
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h).FG ∧
    ∀ x : KY, ∃ a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h, b ≠ 0 ∧ x = a / b

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
