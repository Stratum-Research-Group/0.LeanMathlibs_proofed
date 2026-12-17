import Mathlib
import Desingularization.Statements
import Desingularization.Main
import Together.FFinite.Statement
import Together.FFinite.Resolution

open AlgebraicGeometry CategoryTheory

universe u

namespace Together.LastLinks

open Desingularization Together.FFinite

theorem resolution_fFiniteNoetherian (X : Scheme.{u}) [IsNoetherian X] (hFF : FFiniteNoetherian X)
    (hRed : IsReduced X) :
    ∃ U : X.Opens, (U : Set X) = (singularLocus X)ᶜ ∧ Dense (U : Set X) ∧
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
        (J.support : Set X) ⊆ singularLocus X ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
        IsIso (π ∣_ U) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩) :=
  resolutionOfFFinite resolutionTheorem X hFF hRed

theorem strictLogResolution_fFiniteNoetherian (X : Scheme.{u}) [IsNoetherian X] (hFF : FFiniteNoetherian X)
    (hRed : IsReduced X) (B : TopologicalSpace.Closeds X) (hB : singularLocus X ⊆ B)
    (hBi : interior (B : Set X) = ∅) :
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), IsStrictLogResolution B J π :=
  strictLogResolutionOfFFinite strictLogResolutionTheorem X hFF hRed B hB hBi

theorem logResolutionOfPairs_fFiniteNoetherian (X : Scheme.{u}) [IsNoetherian X] (hFF : FFiniteNoetherian X)
    (hRed : IsReduced X) (Z : TopologicalSpace.Closeds X) (hZ : interior (Z : Set X) = ∅) :
    ∃ (U : X.Opens) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
      (U : Set X) = ((Z : Set X) ∪ singularLocus X)ᶜ ∧
      (J.support : Set X) ⊆ (Z : Set X) ∪ singularLocus X ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
      IsIso (π ∣_ U) ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
        ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩) :=
  logResolutionOfPairsOfFFinite logResolutionOfPairsTheorem X hFF hRed Z hZ

theorem principalization_fFiniteNoetherian (X : Scheme.{u}) [IsNoetherian X] (hFF : FFiniteNoetherian X)
    (hRed : IsReduced X) (I : X.IdealSheafData) :
    ∃ (U : X.Opens) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData) (π₂ : W ⟶ X₁),
      (U : Set X) = ((I.support : Set X) ∪ singularLocus X)ᶜ ∧
      IsBlowup π₁ I ∧ IsBlowup π₂ J ∧ (∀ y ∈ J.support, π₁ y ∉ U) ∧
      IsProper (π₂ ≫ π₁) ∧ IsRegular W ∧ IsIso ((π₂ ≫ π₁) ∣_ U) ∧
      IsEffectiveCartier (I.comap (π₂ ≫ π₁)) ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
        ⟨(π₂ ≫ π₁).base ⁻¹' (U : Set X)ᶜ,
          IsClosed.preimage (π₂ ≫ π₁).base.hom.continuous U.isOpen.isClosed_compl⟩) :=
  principalizationOfFFinite principalizationTheorem X hFF hRed I

theorem localUniformization_fFiniteNoetherian (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X]
    (hFF : FFiniteNoetherian X) (V : ValuationSubring X.functionField) (x : X)
    (hV : DominatesLocalRingAt V x) :
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (w : W),
      (J.support : Set X) ⊆ singularLocus X ∧ IsBlowup π J ∧ HasCenterAt V π w ∧ π w = x ∧
        IsRegularLocalRing (W.presheaf.stalk w) :=
  localUniformizationOfFFinite localUniformizationTheorem X hFF V x hV

theorem logResolutionOver_fFiniteRing (R : Type u) [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hF : (frobenius R p).Finite) : LogResolutionOver R :=
  logResolutionOverFFiniteRing logResolutionOverQuasiExcellent R p hF

end Together.LastLinks
