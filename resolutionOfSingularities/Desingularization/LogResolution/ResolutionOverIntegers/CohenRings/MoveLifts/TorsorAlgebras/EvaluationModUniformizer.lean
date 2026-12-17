import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartsOfBoundaryVariety
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

abbrev MvPolynomialModUniformizer {Rb : Type u} [CommRing Rb] (πb : Rb) (N1 : ℕ) :=
  MvPolynomial (Fin N1) Rb ⧸ Ideal.span {(MvPolynomial.C πb : MvPolynomial (Fin N1) Rb)}

abbrev AwayModUniformizer {Rb : Type u} [CommRing Rb] (πb : Rb) {N1 : ℕ} (H : MvPolynomial (Fin N1) Rb) :=
  Localization.Away H ⧸ Ideal.span {algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H) (MvPolynomial.C πb)}

section
variable {Rb : Type u} [CommRing Rb] (πb : Rb) {E : Type u} [CommRing E] {N1 nB : ℕ}

def IsEvalModUniformizer (q : E →+* Rb ⧸ Ideal.span {πb}) (bP : Fin nB → MvPolynomial (Fin N1) Rb)
    (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1) : Prop :=
  (∀ (e : E) (x : Rb), q e = Ideal.Quotient.mk _ x → ε (MvPolynomial.C e) = Ideal.Quotient.mk _ (MvPolynomial.C x)) ∧
  ∀ c, ε (MvPolynomial.X c) = Ideal.Quotient.mk _ (bP c)

def IsBaseMapModUniformizer (H : MvPolynomial (Fin N1) Rb) (q : E →+* Rb ⧸ Ideal.span {πb}) (s : E →+* AwayModUniformizer πb H) : Prop :=
  ∀ (e : E) (x : Rb), q e = Ideal.Quotient.mk _ x → s e = Ideal.Quotient.mk _ (algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin N1) Rb))
end

def ExistsUniqueEvalModUniformizer : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (E : Type u) [CommRing E] (N1 nB : ℕ)
  (q : E →+* Rb ⧸ Ideal.span {πb}) (bP : Fin nB → MvPolynomial (Fin N1) Rb), ∃! ε, IsEvalModUniformizer πb q bP ε

def IsHomogeneousOfWeight {Rb : Type u} [CommRing Rb] {W : Type} [AddCommGroup W] {N1 : ℕ} (pc : W → Set Rb) (wβ : Fin N1 → W) (w : W)
    (P : MvPolynomial (Fin N1) Rb) : Prop :=
  ∀ d ∈ P.support, ∃ l, P.coeff d ∈ pc l ∧ l + ∑ b, d b • wβ b = w

def IsGradingBySubsets {Rb : Type u} [CommRing Rb] {W : Type} [AddCommGroup W] (pc : W → Set Rb) : Prop :=
  (1 : Rb) ∈ pc 0 ∧ (∀ l, (0 : Rb) ∈ pc l) ∧ (∀ l l' x y, x ∈ pc l → y ∈ pc l' → x * y ∈ pc (l + l')) ∧
    ∀ l x y, x ∈ pc l → y ∈ pc l → x + y ∈ pc l

def ExistsWeightZeroLiftConstCoeffOne : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (E : Type u) [CommRing E] (N1 nB : ℕ) (W : Type) [AddCommGroup W]
  (pc : W → Set Rb) (wβ : Fin N1 → W) (q : E →+* Rb ⧸ Ideal.span {πb}) (bP : Fin nB → MvPolynomial (Fin N1) Rb)
  (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1) (h₁ : MvPolynomial (Fin nB) E),
  IsEvalModUniformizer πb q bP ε → IsGradingBySubsets pc → (∀ c, (bP c).IsHomogeneous 1 ∧ IsHomogeneousOfWeight pc wβ 0 (bP c)) → MvPolynomial.constantCoeff h₁ = 1 →
  (∀ d, ∃ x ∈ pc 0, q (h₁.coeff d) = Ideal.Quotient.mk _ x) →
  ∃ H₁ : MvPolynomial (Fin N1) Rb, Ideal.Quotient.mk _ H₁ = ε h₁ ∧ MvPolynomial.constantCoeff H₁ = 1 ∧ IsHomogeneousOfWeight pc wβ 0 H₁

def ExistsEvalModUniformizerAndInvolution : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (E : Type u) [CommRing E] (N1 nB : ℕ)
  (q : E →+* Rb ⧸ Ideal.span {πb}) (bP : Fin nB → MvPolynomial (Fin N1) Rb) (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1)
  (τ : ZeroSectionNbhdMap E nB) (h' : MvPolynomial (Fin nB) E) (H₁ H : MvPolynomial (Fin N1) Rb) (s : E →+* AwayModUniformizer πb H),
  IsEvalModUniformizer πb q bP ε → Ideal.Quotient.mk _ H₁ = ε (τ.h * h') → H₁ ∣ H → IsBaseMapModUniformizer πb H q s →
  (∃ (r : Localization.Away τ.h →+* Localization.Away (τ.h * h'))
      (i : Localization.Away (τ.h * h') →+* Localization.Away (τ.h * h')),
      r.comp (algebraMap (MvPolynomial (Fin nB) E) (Localization.Away τ.h)) =
        algebraMap (MvPolynomial (Fin nB) E) (Localization.Away (τ.h * h')) ∧
      (∀ e, i (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) E)) = r (τ.tau e)) ∧
      (∀ c, i (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) E)) =
        -algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) E)) ∧ i.comp i = RingHom.id _) →
  ∃ sb sb' : Localization.Away τ.h →+* AwayModUniformizer πb H,
    sb.comp τ.baseMap = s ∧ (∀ c, sb (τ.fiberCoord c) = Ideal.Quotient.mk _ (algebraMap _ _ (bP c))) ∧
    (∀ (z : MvPolynomial (Fin nB) E) (P : MvPolynomial (Fin N1) Rb), ε z = Ideal.Quotient.mk _ P →
      sb (algebraMap _ _ z) = Ideal.Quotient.mk _ (algebraMap _ _ P)) ∧
    sb'.comp τ.baseMap = sb.comp τ.tau ∧ (∀ c, sb' (τ.fiberCoord c) = -sb (τ.fiberCoord c)) ∧ sb'.comp τ.tau = s

def ExistsHomogeneousFractionLifts : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (E : Type u) [CommRing E] (N1 nB M : ℕ) (W : Type) [AddCommGroup W]
  (pc : W → Set Rb) (wβ : Fin N1 → W) (wθ : Fin M → W) (τ : ZeroSectionNbhdMap E nB) (H₁ : MvPolynomial (Fin N1) Rb)
  (sb : Localization.Away τ.h →+* AwayModUniformizer πb H₁) (th : Fin M → E),
  (∀ m, ∃ (k : ℕ) (P : MvPolynomial (Fin N1) Rb), IsHomogeneousOfWeight pc wβ (wθ m) P ∧
    sb (τ.tau (th m)) * Ideal.Quotient.mk _ (algebraMap _ _ H₁) ^ k = Ideal.Quotient.mk _ (algebraMap _ _ P)) →
  ∃ θB : Fin M → Localization.Away H₁, ∀ m, Ideal.Quotient.mk _ (θB m) = sb (τ.tau (th m)) ∧
    ∃ (k : ℕ) (P : MvPolynomial (Fin N1) Rb), IsHomogeneousOfWeight pc wβ (wθ m) P ∧ θB m * algebraMap _ _ H₁ ^ k = algebraMap _ _ P

def FormallyUnramifiedAtUniformizerPrimes : Prop := ∀ (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (A : Type u) [CommRing A] [Algebra kb A]
  [Algebra.FiniteType kb A] (π : A)
  (r M Eω nB : ℕ) (E : Type u) [CommRing E] [Algebra (IntegralCoordinateRing kb r M) E] [Algebra.FormallyUnramified (IntegralCoordinateRing kb r M) E]
  (e : kb →+* E) (τ : ZeroSectionNbhdMap E nB) (X : Fin r → A) (θB : Fin M → A) (ω : Fin Eω → A) (bix : Fin nB → Fin Eω)
  (s : E →+* A ⧸ Ideal.span {π}) (sb sb' : Localization.Away τ.h →+* A ⧸ Ideal.span {π}),
  π ∈ Subring.closure (Set.range X) →
  sb.comp τ.baseMap = s → (∀ c, sb (τ.fiberCoord c) = Ideal.Quotient.mk _ (ω (bix c))) →
  sb'.comp τ.baseMap = sb.comp τ.tau → (∀ c, sb' (τ.fiberCoord c) = -sb (τ.fiberCoord c)) → sb'.comp τ.tau = s →
  (∀ c : kb, s (e c) = algebraMap kb _ c) → (∀ c : kb, sb (τ.tau (e c)) = algebraMap kb _ c) →
  (∀ a, sb (τ.tau (algebraMap (IntegralCoordinateRing kb r M) E (MvPolynomial.X (Sum.inl a)))) = Ideal.Quotient.mk _ (X a)) →
  (∀ m, sb (τ.tau (algebraMap (IntegralCoordinateRing kb r M) E (MvPolynomial.X (Sum.inr m)))) = Ideal.Quotient.mk _ (θB m)) →
  (∀ f : A ⧸ Ideal.span {π}, ∃ u w, IsUnit w ∧ f * w = u ∧
    u ∈ Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {π}) (ω b)) ∧
    w ∈ Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {π}) (ω b))) →
  ∀ (Q : Ideal A) [Q.IsPrime], π ∈ Q →
    ((algebraMap A (Localization.AtPrime Q)).comp
      (MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω))).toRingHom).FormallyUnramified

def MulPolyWeightZeroConstCoeffOneMod : Prop := ∀ (Rb : Type u) [CommRing Rb] (πb : Rb) (N1 : ℕ) (W : Type) [AddCommGroup W] (pc : W → Set Rb)
  (wβ : Fin N1 → W) (H₁ F : MvPolynomial (Fin N1) Rb) (k : ℕ) (f : Localization.Away H₁), IsGradingBySubsets pc →
  MvPolynomial.constantCoeff H₁ = 1 → IsHomogeneousOfWeight pc wβ 0 H₁ → IsHomogeneousOfWeight pc wβ 0 F → f * algebraMap _ _ H₁ ^ k = algebraMap _ _ F →
  f - 1 ∈ Ideal.span {algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H₁) (MvPolynomial.C πb)} →
  IsHomogeneousOfWeight pc wβ 0 (H₁ * F) ∧ ∃ c, MvPolynomial.constantCoeff (H₁ * F) = 1 + πb * c

def IsPBasisOfFormallyUnramified : Prop := ∀ (kb K : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] [Field K] [Algebra kb K] (A : Subalgebra kb K) {d : ℕ}
  (z : Fin d → A), (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
  (MvPolynomial.aeval (R := ℤ) z).toRingHom.FormallyUnramified → A.FG →
  (∃ z₀ : Fin d → K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing (ringExpChar kb) z₀) →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing (ringExpChar kb) z ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing (ringExpChar kb) (fun a => (z a : K))

def AwayEquivProductChart : Prop := ∀ (kb Kb K : Type u) [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (N1 : ℕ)
  (ib : Kb →ₐ[kb] K) (β : Fin N1 → K) (Rb : Subalgebra kb Kb) (H : MvPolynomial (Fin N1) Rb),
  AlgebraicIndependent ib.fieldRange β → H ≠ 0 →
  ∃ e : Localization.Away H ≃+*
      productChart ib β Rb (MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) H)),
    (∀ x : Rb, ((e (algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin N1) Rb))) : K) = ib x) ∧
    ∀ b, ((e (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin N1) Rb))) : K) = β b

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
