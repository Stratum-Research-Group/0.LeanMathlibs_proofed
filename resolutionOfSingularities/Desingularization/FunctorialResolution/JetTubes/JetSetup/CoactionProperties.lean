import Desingularization.FunctorialResolution.JetTubes.WeightComponents.ActionOnPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.PatchDenominators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsHomogeneous.GradedFrames
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StandardPatches
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TwistInvariance
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev GroupFunctionField : Type u := _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField

abbrev coaction (hρ : IsRepresentation S.ρ) : S.AmbientFunctionField →ₐ[k] S.GroupFunctionField := extendedCoaction S.ρ hρ S.M

def coactionGrading (hρ : IsRepresentation S.ρ) : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField (S.jetData.rank + 2) := Classical.choose (exists_torus_grading_of_diagonal_representation S.ρ hρ S.M)

def LocalPointsLift : Prop :=
  ∀ h ∈ S.quotientIdealA, ∀ φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)),
    S.IsCoordinateCompatible h φ → φ.Smooth → Function.Surjective (PrimeSpectrum.comap φ) →
    ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (y : S.DilatationPolynomialRing h →ₐ[k] Λ),
      ∃ (Λ' : Type u) (_ : CommRing Λ') (_ : IsLocalRing Λ') (_ : Algebra k Λ') (ι : Λ →ₐ[k] Λ')
        (ξ : S.ParameterRing →ₐ[k] Λ') (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
        Function.Injective ι ∧
          (IsLocalization.Away.lift _ hu).comp φ = (ι : Λ →+* Λ').comp (y : S.DilatationPolynomialRing h →+* Λ)

variable (hρ : IsRepresentation S.ρ)

def CoactionPreservesBaseAlgebra : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ a, ∀ f ∈ S.baseAlgebra, S.coaction hρ f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a)

def CenterVanishingCoactionInvariant : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ (a a' : Fin D.numPatches) (R : Subalgebra k S.GroupFunctionField),
    coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R → (S.coaction hρ (D.patchDenominator a'))⁻¹ ∈ R →
    ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ψ : R →ₐ[k] Λ),
      (∀ s ∈ D.centerSet a, ∀ hs : algebraMap S.AmbientFunctionField S.GroupFunctionField s ∈ R, ψ ⟨_, hs⟩ = 0) ↔
        (∀ s ∈ D.centerSet a', ∀ hs : S.coaction hρ s ∈ R, ψ ⟨_, hs⟩ = 0)

def CenterIdealCoactionStable : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ a a', ∀ s ∈ D.centerSet a',
    IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) (S.coaction hρ (D.patchDenominator a'))) (D.centerSet a) (S.coaction hρ s)

def TranslatedDenominatorsGenerateUnitIdeal : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → D.IsCovering → ∀ a, ∃ c : Fin D.numPatches → S.GroupFunctionField,
    (∀ a', c a' ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) ∧ ∑ a', c a' * S.coaction hρ (D.patchDenominator a') = 1

def FittingIdealCoactionStable : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial →
    (∀ a a', ∀ s ∈ D.fittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.fittingSet a) (S.coaction hρ s)) ∧
    ∀ a a' (j : Fin (D.numFittingGenerators a)), ∃ d : Fin (D.numFittingGenerators a') → S.GroupFunctionField,
      (∀ j', d j' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      algebraMap S.AmbientFunctionField S.GroupFunctionField (D.fittingGenerator a j) = ∑ j', d j' * S.coaction hρ (D.fittingGenerator a' j')

def WeightedFittingIdealCoactionStable : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial →
    (∀ a a', ∀ s ∈ D.weightedFittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.weightedFittingSet a) (S.coaction hρ s)) ∧
    ∀ a a' (e : Fin (D.numWeightedFittingGenerators a)), ∃ d : Fin (D.numWeightedFittingGenerators a') → S.GroupFunctionField,
      (∀ e', d e' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      algebraMap S.AmbientFunctionField S.GroupFunctionField (D.weightedFittingGenerator a e) = ∑ e', d e' * S.coaction hρ (D.weightedFittingGenerator a' e')

def ExistsHomogeneousGenerators : Prop :=
  ∀ (B : Subalgebra k S.AmbientFunctionField) (p : S.AmbientFunctionField) (Sg : Set S.AmbientFunctionField), (S.coactionGrading hρ).IsInvariant B → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) p → p ∈ B → p⁻¹ ∈ B →
    Sg ⊆ B → Sg.Finite → (∀ s ∈ Sg, IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) B (S.coaction hρ p)) Sg (S.coaction hρ s)) →
    ∃ G : Set S.AmbientFunctionField, G.Finite ∧ G ⊆ B ∧ (∀ f ∈ G, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) f) ∧ _root_.Desingularization.LogRegularModels.spanIn B G = _root_.Desingularization.LogRegularModels.spanIn B Sg

def PatchAlgebrasGradingInvariant : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (D.firstDenominator a) → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (D.secondDenominator a) →
    (S.coactionGrading hρ).IsInvariant (D.patchRing a) ∧ ((∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (D.centerGenerator a i)) → (S.coactionGrading hρ).IsInvariant (D.blowupChart a))

def CoactionPreservesIntegrallyClosedSpans : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ (a a' : Fin D.numPatches) (Sg : Set S.AmbientFunctionField), Sg ⊆ D.blowupChart a' → Sg.Finite →
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : D.blowupChart a' | (x : S.AmbientFunctionField) ∈ Sg}) =
      ((Ideal.span {x : D.blowupChart a' | (x : S.AmbientFunctionField) ∈ Sg} : Ideal (D.blowupChart a')) : Set (D.blowupChart a')) →
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) |
        ∃ s ∈ Sg, (x : S.GroupFunctionField) = S.coaction hρ s}) =
      ((Ideal.span {x : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) | ∃ s ∈ Sg, (x : S.GroupFunctionField) = S.coaction hρ s} :
        Ideal (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')))) :
        Set (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))))

def ExistsHomogeneousAtlas : Prop :=
  ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → D.IsCovering → (∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (D.firstDenominator a) ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (D.secondDenominator a)) →
    D.IsActionStable (S.coaction hρ) →
    ∃ D' : S.PatchAtlas, D'.IsAdmissible ∧ D'.AllPatchesStandardOrTrivial ∧ D'.IsCovering ∧ D'.IsHomogeneous (S.coactionGrading hρ) ∧ D'.IsActionStable (S.coaction hρ)

def ExistsHomogeneousCoverOfBaseIdeal : Prop :=
  ∃ Hs : Finset (MvPolynomial (Fin S.L) k), (∀ h ∈ Hs, h ∈ S.quotientIdealA ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.baseEmbedding h)) ∧
    S.quotientIdealA ≤ (Ideal.span (Hs : Set (MvPolynomial (Fin S.L) k)) ⊔ S.quotientIdealI).radical

def ExistsHomogeneousPatchData : Prop :=
  ∀ h ∈ S.quotientIdealA, ∀ hh : S.baseEmbedding h ≠ 0, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.baseEmbedding h) →
    ∃ (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (Bs : Finset (S.DilatationPolynomialRing h)), S.chartParameter h ^ S.innerBound ∈ 𝔞 ∧
      (∀ φ', S.IsCoordinateCompatible h φ' → S.BlowupChartCharacterizesFrameLocus h φ' 𝔞 𝔟) ∧ (Bs : Set (S.DilatationPolynomialRing h)) ⊆ 𝔟 ∧
      (∀ b ∈ Bs, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (toField hh b)) ∧ 𝔟 ≤ (Ideal.span (Bs : Set (S.DilatationPolynomialRing h))).radical

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
