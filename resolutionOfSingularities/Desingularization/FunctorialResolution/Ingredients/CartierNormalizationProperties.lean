import Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenters
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def IsEffectiveCartierOfStalkwisePrincipal : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (I : X.IdealSheafData),
    (∀ x : X, ∃ (U : X.affineOpens) (hx : x ∈ U.1) (t : X.presheaf.stalk x),
      t ∈ nonZeroDivisors (X.presheaf.stalk x) ∧
        (I.ideal U).map (X.presheaf.germ U.1 x hx).hom = Ideal.span {t}) →
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I

def NormalizationDescIsIsoOfBirational : Prop :=
  ∀ (X N S : Scheme.{u}) (τ : X ⟶ N) (ν : N ⟶ S) [IsIntegralHom ν] [QuasiCompact (τ ≫ ν)]
    [QuasiSeparated (τ ≫ ν)] [IsProper τ] [IsLocallyNoetherian N] [IsReduced X], IsNormalScheme N →
    (∃ U : N.Opens, Dense (U : Set N) ∧ IsIso (τ ∣_ U) ∧ Dense ((τ ⁻¹ᵁ U : X.Opens) : Set X)) →
    IsIso ((τ ≫ ν).normalizationDesc τ ν rfl)

def ResidualIdealOfIntegralDependence : Prop :=
  ∀ (N W : Scheme.{u}) [IsAffine W] (f : N ⟶ W) (𝔞 𝔎 : Ideal Γ(W, ⊤)) (n : ℕ), IsLocallyNoetherian N →
    IsNormalScheme N → Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap f) →
    (∀ x ∈ 𝔎, x ∈ integralClosureSet (𝔞 ^ n)) →
    ∃ KK : N.IdealSheafData,
      Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop (𝔞 ^ n)).comap f) ∧
      (Scheme.IdealSheafData.ofIdealTop 𝔎).comap f =
        (Scheme.IdealSheafData.ofIdealTop (𝔞 ^ n)).comap f * KK ∧
      ∀ y ∈ KK.support,
        integralClosureSet (𝔎.map (algebraMap Γ(W, ⊤)
          (Localization.AtPrime ((isAffineOpen_top W).primeIdealOf ⟨f y, trivial⟩).asIdeal))) ≠
        integralClosureSet ((𝔞 ^ n).map (algebraMap Γ(W, ⊤)
          (Localization.AtPrime ((isAffineOpen_top W).primeIdealOf ⟨f y, trivial⟩).asIdeal)))

end Desingularization.FunctorialResolution.Ingredients
