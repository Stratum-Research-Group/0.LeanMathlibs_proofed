import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev DilatationPolynomialRing (h : MvPolynomial (Fin S.L) k) : Type u := MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h)

abbrev ParameterAwayLocalization (h : MvPolynomial (Fin S.L) k) (b : S.DilatationPolynomialRing h) : Type u := Localization.Away (b * S.chartParameter h)

def adjoinedChart (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) : Subalgebra (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) :=
  Algebra.adjoin (S.DilatationPolynomialRing h)
    ({algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) * IsLocalization.Away.invSelf (b * S.chartParameter h)} ∪
      {x | ∃ a ∈ 𝔞, x = algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (a * b ^ S.innerBound) *
        IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound})

def normalizedChart (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) : Subalgebra (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) :=
  (integralClosure (S.adjoinedChart h 𝔞 b) (S.ParameterAwayLocalization h b)).restrictScalars (S.DilatationPolynomialRing h)

abbrev toNormalizedChart (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) : S.DilatationPolynomialRing h →+* S.normalizedChart h 𝔞 b :=
  algebraMap (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b)

abbrev normalizedChartParameter (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) : S.normalizedChart h 𝔞 b :=
  S.toNormalizedChart h 𝔞 b (S.chartParameter h)

def formalFiberDistance {κ : Type u} [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ) : ℝ :=
  sInf ((fun P : Q.FibrePoint (HahnRing κ) => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P)) ''
    {P | P.HasParameter (S.tValue ξ) ∧ ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c})

def NormalizedIdealsExist : Prop :=
  ∀ h ∈ S.quotientIdealA, ∀ φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)),
    (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p)) →
    (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) →
    ∀ 𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h), S.chartParameter h ^ S.innerBound ∈ 𝔞 →
      (∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤))) →
      ∀ b ∈ 𝔟, ∃ (n : ℕ) (jj nf : Ideal (S.normalizedChart h 𝔞 b)),
        S.normalizedChartParameter h 𝔞 b ^ n ∈ jj ∧ S.normalizedChartParameter h 𝔞 b ^ n ∈ nf ∧
        Desingularization.FunctorialResolution.Ingredients.integralClosureSet jj = (jj : Set (S.normalizedChart h 𝔞 b)) ∧ Desingularization.FunctorialResolution.Ingredients.integralClosureSet nf = (nf : Set (S.normalizedChart h 𝔞 b)) ∧
        ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
          ∀ (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
            (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
            (∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) →
            ∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
              (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
              S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent →
              ∀ (Dim : ℕ) {n₁ n₁' : ℕ} {a₁ a₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
                (hP : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))),
                hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P h₁ h₂ hP Dim →
                (Dim = 0 ∨ fittingValueAtArc k P h₁ h₂ hP (Dim - 1) = 0) →
                supNorm y (jj : Set (S.normalizedChart h 𝔞 b)) = fittingValueAtArc k P h₁ h₂ hP Dim ∧
                supNorm y (nf : Set (S.normalizedChart h 𝔞 b)) =
                  fittingValueAtArc k P h₁ h₂ hP Dim * max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
