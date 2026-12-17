import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartMapProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameChartsInFractionField
import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.ChartFamilies.ChartParameters
import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.MapsIntoNormalCharts
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

abbrev tubeToFraction : S.TubeRing i j →+* S.FrameChartField TA g Jm := (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp (S.toFrameChartAlgebra TA g Jm)

variable [IsDomain (S.FrameChartAlgebra TA g Jm)]

abbrev chartRing (w : S.FrameChartAlgebra TA g Jm) : Subalgebra k (S.FrameChartField TA g Jm) :=
  Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm w)

abbrev discriminantInFraction : S.FrameChartField TA g Jm := S.tubeToFraction TA g Jm (TA.embeddingData.jacobianDet g Jm)

theorem discriminantInFraction_mem (w : S.FrameChartAlgebra TA g Jm) : S.discriminantInFraction TA g Jm ∈ S.chartRing TA g Jm w := by
  show _ ∈ Algebra.adjoin k _
  exact Algebra.subset_adjoin (Or.inl ⟨S.toFrameChartAlgebra TA g Jm (TA.embeddingData.jacobianDet g Jm), rfl⟩)

def IsDescentPatch (D : S.PatchAtlas) (a : Fin D.numPatches) : Prop :=
  ∃ (h : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) (n : ℕ) (jj nf : Ideal (S.normalizedChart h 𝔞 b)),
    D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf

def SubchartProperties (D : S.PatchAtlas) (a : Fin D.numPatches) (Ψ : S.AmbientFunctionField →ₐ[k] S.FrameChartField TA g Jm) (X' : Subalgebra k (S.FrameChartField TA g Jm)) :
    Prop :=
  X'.FG ∧ Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField X' ∧
    (∃ hXX : ∀ x ∈ D.patchRing a, Ψ x ∈ X', (SmoothRestriction.restrictMap Ψ (D.patchRing a) X' hXX).Smooth) ∧
    (∀ e, S.tubeToFraction TA g Jm e ∈ X') ∧
    (∀ z, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ X') ∧
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
      (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))))⁻¹ ∈ X' ∧
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameFactor TA g Jm))⁻¹ ∈ X'

def PatchMembership (D : S.PatchAtlas) (i' : D.ChartIndex) (Ψ : S.AmbientFunctionField →ₐ[k] S.FrameChartField TA g Jm) (X' : Subalgebra k (S.FrameChartField TA g Jm)) : Prop :=
  ∃ (hTP : Ψ S.tCoordinate ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') (hj₀ : Ψ (D.fittingGenerator i'.1 i'.2.1) ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
    (hn₀ : Ψ (D.mixedGenerator i'.1 i'.2.2) ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i'),
    SmoothRestriction.ChartFamilies.SupNormEqOnPoints (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') hTP
      (insert (Ψ S.tCoordinate ^ S.innerBound) (S.tubeToFraction TA g Jm '' (TA.embeddingData.vanishingIdeal S.innerBound : Set (S.TubeRing i j)))) (pow_mem hTP S.innerBound) ∧
    SmoothRestriction.ChartFamilies.SupNormEqOnPoints (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') hTP (S.tubeToFraction TA g Jm '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j))) hj₀ ∧
    SmoothRestriction.ChartFamilies.SupNormEqOnPoints (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') hTP
      (S.tubeToFraction TA g Jm '' (TA.embeddingData.newtonIdeal S.tubeLevel : Set (S.TubeRing i j)) ∪
        (fun x => Ψ S.tCoordinate ^ S.M * x) '' (S.tubeToFraction TA g Jm '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j)))) hn₀ ∧
    (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') ^ n ∈
      Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i' |
        (p : S.FrameChartField TA g Jm) ∈ S.tubeToFraction TA g Jm '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j))}) ∧
    (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') ^ n ∈
      Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i' |
        (p : S.FrameChartField TA g Jm) ∈ S.tubeToFraction TA g Jm '' (TA.embeddingData.newtonIdeal S.tubeLevel : Set (S.TubeRing i j)) ∪
          (fun x => Ψ S.tCoordinate ^ S.M * x) '' (S.tubeToFraction TA g Jm '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j)))}) ∧
    (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') ^ n ∈
      Ideal.span {(⟨_, hj₀⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')}) ∧
    (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') ^ n ∈
      Ideal.span {(⟨_, hn₀⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')})

def ParameterPowersAt (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (D : S.PatchAtlas)
    (hG : D.IsAdmissible) (a : Fin D.numPatches) (w : S.FrameChartAlgebra TA g Jm) : Prop :=
  (∀ hD0 : ∀ x ∈ D.blowupChart a, S.coordinateFieldMap TA g Jm hu hinj x ∈ S.chartRing TA g Jm w,
    (∃ n : ℕ, (⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩ : S.chartRing TA g Jm w) ^ n ∈
      Ideal.span (Set.range fun j =>
        (⟨S.coordinateFieldMap TA g Jm hu hinj (D.fittingGenerator a j), hD0 _ (hG.fittingGenerator_mem a j)⟩ : S.chartRing TA g Jm w))) ∧
    (∃ n : ℕ, (⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩ : S.chartRing TA g Jm w) ^ n ∈
      Ideal.span (Set.range fun e =>
        (⟨S.coordinateFieldMap TA g Jm hu hinj (D.mixedGenerator a e), hD0 _ (ChartSubalgebras.selected_mem_base D hG a e)⟩ : S.chartRing TA g Jm w))) ∧
    (∃ n : ℕ, (⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩ : S.chartRing TA g Jm w) ^ n ∈
      Ideal.span {(⟨S.discriminantInFraction TA g Jm, S.discriminantInFraction_mem TA g Jm w⟩ : S.chartRing TA g Jm w)}) ∧
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ (S.chartRing TA g Jm w) ⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
        supNorm y (Ideal.span (Set.range fun j =>
          (⟨S.coordinateFieldMap TA g Jm hu hinj (D.fittingGenerator a j), hD0 _ (hG.fittingGenerator_mem a j)⟩ : S.chartRing TA g Jm w)) : Set (S.chartRing TA g Jm w)) =
        supNorm y (Ideal.span {(⟨S.discriminantInFraction TA g Jm, S.discriminantInFraction_mem TA g Jm w⟩ : S.chartRing TA g Jm w)} : Set (S.chartRing TA g Jm w))) ∧
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ (S.chartRing TA g Jm w) ⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
        supNorm y (Ideal.span (Set.range fun e =>
          (⟨S.coordinateFieldMap TA g Jm hu hinj (D.mixedGenerator a e), hD0 _ (ChartSubalgebras.selected_mem_base D hG a e)⟩ : S.chartRing TA g Jm w)) :
            Set (S.chartRing TA g Jm w)) =
        supNorm y (Ideal.span {(⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩ : S.chartRing TA g Jm w) ^ S.M *
          ⟨S.discriminantInFraction TA g Jm, S.discriminantInFraction_mem TA g Jm w⟩} : Set (S.chartRing TA g Jm w)))) ∧
  ∀ X' : Subalgebra k (S.FrameChartField TA g Jm), S.SubchartProperties TA g Jm D a (S.coordinateFieldMap TA g Jm hu hinj) X' → X' ≤ S.chartRing TA g Jm w →
    ∀ (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)),
      S.PatchMembership TA g Jm D (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.coordinateFieldMap TA g Jm hu hinj) X'

end

def ChartFiniteType : Prop :=
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) → IsDomain (S.FrameChartAlgebra TA g Jm) → Algebra.FiniteType k (S.FrameChartAlgebra TA g Jm)

def ChartCoverProperty (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → D.IsAdmissible → D.AllPatchesStandardOrTrivial → D.IsCovering →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)),
    ∃ (N : ℕ) (pa : Fin N → Fin D.numPatches) (w : Fin N → S.FrameChartAlgebra TA g Jm) (e₁ e₂ e₃ : Fin N → ℕ),
      S.frameFactor TA g Jm ≠ 0 ∧ Ideal.span (Set.range w) ⊔ Ideal.span {S.tubeParameter TA g Jm} = ⊤ ∧
      ∀ x, w x ≠ 0 ∧ S.IsDescentPatch D (pa x) ∧
        S.frameChartToField TA g Jm (w x) = S.frameChartToField TA g Jm (S.frameFactor TA g Jm) ^ e₁ x *
          S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator (pa x)) ^ e₂ x * S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator (pa x)) ^ e₃ x ∧
        (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm (w x) ∧
        (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator (pa x)))⁻¹ ∈ S.chartRing TA g Jm (w x) ∧
        (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator (pa x)))⁻¹ ∈ S.chartRing TA g Jm (w x)

def ChartComparisonProperty (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → ∀ hG : D.IsAdmissible, D.AllPatchesStandardOrTrivial → D.IsCovering →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)},
    S.jetData.degree i = (a' + 1, 0) → S.jetData.degree j = (0, b' + 1) → ∀ (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
      (a : Fin D.numPatches), S.IsDescentPatch D a → ∀ (w : S.FrameChartAlgebra TA g Jm), w ≠ 0 →
      (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      S.ParameterPowersAt TA g Jm hu hinj D hG a w

def SmoothSubchartExists (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → D.IsAdmissible → D.AllPatchesStandardOrTrivial → D.IsCovering →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
      (a : Fin D.numPatches), S.IsDescentPatch D a → ∀ (w : S.FrameChartAlgebra TA g Jm), w ≠ 0 →
      (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator a))⁻¹ ∈ S.chartRing TA g Jm w →
      ∃ X' : Subalgebra k (S.FrameChartField TA g Jm), S.SubchartProperties TA g Jm D a (S.coordinateFieldMap TA g Jm hu hinj) X' ∧ X' ≤ S.chartRing TA g Jm w

def NormalCoordinatesInChart : Prop :=
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    [IsDomain (S.FrameChartAlgebra TA g Jm)] [IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (hf : S.frameFactor TA g Jm ≠ 0),
    ∀ x ∈ S.normalizedBaseAlgebra, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hf).range

def DescentCoordinatesInChart (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → D.IsAdmissible → D.AllPatchesStandardOrTrivial →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0), IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm) →
    IsUnit (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s) (S.frameFactor TA g Jm)) →
    (∀ x ∈ S.normalizedBaseAlgebra, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range) →
    ∀ a, S.IsDescentPatch D a →
    (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator a))⁻¹ ∈ (S.awayToFractionField TA g Jm hs).range →
    (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator a))⁻¹ ∈ (S.awayToFractionField TA g Jm hs).range →
    ∀ x ∈ D.blowupChart a, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range

def ChartSmoothness : Prop :=
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) → ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)], IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm) →
    ∀ (D : S.PatchAtlas), D.IsAdmissible → ∀ (i' : D.ChartIndex) (Ψ : S.AmbientFunctionField →ₐ[k] S.FrameChartField TA g Jm) (X' : Subalgebra k (S.FrameChartField TA g Jm)),
    S.SubchartProperties TA g Jm D i'.1 Ψ X' → S.PatchMembership TA g Jm D i' Ψ X' →
    S.tubeToFraction TA g Jm TA.embeddingData.parameter = Ψ S.tCoordinate → S.discriminantInFraction TA g Jm ≠ 0 →
    ∀ (s : S.FrameChartAlgebra TA g Jm) (hs : s ≠ 0), X' ≤ S.chartRing TA g Jm s →
    (∀ x ∈ D.affineChart i', Ψ x ∈ S.chartRing TA g Jm s) →
    (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm))⁻¹ ∈ S.chartRing TA g Jm s →
    (∃ (u : S.FrameChartField TA g Jm) (n : ℕ), u⁻¹ ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i' ∧
      S.frameChartToField TA g Jm s = u ^ n * (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm))⁻¹) →
    ∀ φ : D.affineChart i' →ₐ[k] Localization.Away s, (∀ x, S.awayToFractionField TA g Jm hs (φ x) = Ψ x) →
      letI := φ.toRingHom.toAlgebra
      Algebra.Smooth (D.affineChart i') (Localization.Away s)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
