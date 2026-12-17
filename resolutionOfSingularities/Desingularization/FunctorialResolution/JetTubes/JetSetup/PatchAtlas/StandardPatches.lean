import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartImagesInFunctionField
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def IsCoordinateCompatible (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) : Prop :=
  (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p)) ∧
  ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))

def BlowupChartCharacterizesFrameLocus (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
    (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
      (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
        Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤))

def IsFittingIdealPair (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (𝔞 : Ideal (S.DilatationPolynomialRing h))
    (b : S.DilatationPolynomialRing h) (n : ℕ) (jj nf : Ideal (S.normalizedChart h 𝔞 b)) : Prop :=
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
          supNorm y (nf : Set (S.normalizedChart h 𝔞 b)) = fittingValueAtArc k P h₁ h₂ hP Dim * max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M)

namespace PatchAtlas

variable {S} (D : S.PatchAtlas)

def IsStandardPatch (a : Fin D.numPatches) (h : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) (n : ℕ) (jj nf : Ideal (S.normalizedChart h 𝔞 b)) : Prop :=
  h ∈ S.quotientIdealA ∧ S.IsCoordinateCompatible h φ ∧ S.chartParameter h ^ S.innerBound ∈ 𝔞 ∧
    (∀ φ', S.IsCoordinateCompatible h φ' → S.BlowupChartCharacterizesFrameLocus h φ' 𝔞 𝔟) ∧ b ∈ 𝔟 ∧ S.IsFittingIdealPair h φ 𝔞 b n jj nf ∧
    D.firstDenominator a = S.baseEmbedding h ∧ D.secondDenominator a = toField hh b ∧ D.patchRing a = localizedChart hh b ∧ D.blowupChart a = idealBlowupChart hh 𝔞 b ∧
    _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) (D.centerSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) (insert (S.tCoordinate ^ S.innerBound) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)))) ∧
    _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b))) ∧
    _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (blowupRingToField hh 𝔞 b hb '' (nf : Set (S.normalizedChart h 𝔞 b)))

def IsTrivialPatch (a : Fin D.numPatches) : Prop :=
  D.firstDenominator a = S.tCoordinate ∧ D.secondDenominator a = 1 ∧ D.numCenterGenerators a = 0 ∧ D.fittingSet a = {1} ∧ D.weightedFittingSet a = {1}

def IsStandardOrTrivialPatch (a : Fin D.numPatches) : Prop :=
  D.IsTrivialPatch a ∨ ∃ (h : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) (n : ℕ) (jj nf : Ideal (S.normalizedChart h 𝔞 b)),
    D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf

def AllPatchesStandardOrTrivial : Prop := ∀ a, D.IsStandardOrTrivialPatch a

def IsCovering : Prop :=
  (∃ a, D.IsTrivialPatch a) ∧
  ∃ (Hs : Finset (MvPolynomial (Fin S.L) k)) (𝔞f 𝔟f : ∀ h : MvPolynomial (Fin S.L) k, Ideal (S.DilatationPolynomialRing h)),
    S.quotientIdealA ≤ (Ideal.span (Hs : Set (MvPolynomial (Fin S.L) k)) ⊔ S.quotientIdealI).radical ∧
    ∀ h ∈ Hs, h ∈ S.quotientIdealA ∧ (∀ φ', S.IsCoordinateCompatible h φ' → S.BlowupChartCharacterizesFrameLocus h φ' (𝔞f h) (𝔟f h)) ∧ ∃ hh : S.baseEmbedding h ≠ 0,
      𝔟f h ≤ (Ideal.span {b | ∃ a φ hb n jj nf, D.IsStandardPatch a h hh φ (𝔞f h) (𝔟f h) b hb n jj nf}).radical

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
