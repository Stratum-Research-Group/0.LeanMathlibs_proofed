import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StandardPatches
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

def CoordinateMapInjective : Prop :=
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) → IsDomain (S.FrameChartAlgebra TA g Jm) →
    ∃ hu : S.FrameDenominatorIsUnit TA g Jm, Function.Injective (S.coordinatePolyMap TA g Jm hu)

def PointExtensionsMatchCoordinates : Prop :=
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.FrameChartAlgebra TA g Jm →ₐ[k] HahnRing κ) (ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ),
    (∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
      ξ (S.toFrameChartAlgebra TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) →
    (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (S.frameVariable TA g Jm (Sum.inl (i', j')))) →
    S.frameParameterValue ξ₁ = ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))) →
    (∀ l, S.aValues ξ₁ l = ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inr l)))) →
    S.tValue ξ₁ = ξ (S.tubeParameter TA g Jm) →
    S.xValues ξ₁ = Matrix.vecMul (fun l => ξ (S.tubeCoordinate TA g Jm l)) (S.groupMatrix ξ₁) →
    ∀ (R : Subalgebra k S.AmbientFunctionField) {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0)
      (hR : ∀ x ∈ R, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range) (hm : IsUnit (ξ s)) v
      (hv : S.ambientCoordinate v ∈ R), SmoothCovers.awayPointExtension ξ hm (S.subalgebraToLocalization TA g Jm hu hinj R hs hR ⟨_, hv⟩) = S.pointValues ξ₁ v

def PointExtensionsAgree : Prop :=
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.FrameChartAlgebra TA g Jm →ₐ[k] HahnRing κ)
    (R R' : Subalgebra k S.AmbientFunctionField) {s s' : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hR : ∀ x ∈ R, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range)
    (hR' : ∀ x ∈ R', S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs').range)
    (hm : IsUnit (ξ s)) (hm' : IsUnit (ξ s')) (x : S.AmbientFunctionField) (hx : x ∈ R) (hx' : x ∈ R'),
    SmoothCovers.awayPointExtension ξ hm (S.subalgebraToLocalization TA g Jm hu hinj R hs hR ⟨x, hx⟩) =
      SmoothCovers.awayPointExtension ξ hm' (S.subalgebraToLocalization TA g Jm hu hinj R' hs' hR' ⟨x, hx'⟩)

def HasSmoothChartCover (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → D.IsAdmissible → D.AllPatchesStandardOrTrivial → D.IsCovering →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)},
    S.jetData.degree i = (a' + 1, 0) → S.jetData.degree j = (0, b' + 1) → ∀ (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)),
    ∃ (n : ℕ) (im : Fin n → D.ChartIndex) (s : Fin n → S.FrameChartAlgebra TA g Jm) (hs : ∀ m, s m ≠ 0)
      (hR : ∀ m, ∀ x ∈ D.affineChart (im m), S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm (hs m)).range),
      Ideal.span (Set.range s) ⊔ Ideal.span {S.tubeParameter TA g Jm} = ⊤ ∧
      ∀ m, letI := (S.subalgebraToLocalization TA g Jm hu hinj (D.affineChart (im m)) (hs m) (hR m)).toRingHom.toAlgebra
        Algebra.Smooth (D.affineChart (im m)) (Localization.Away (s m))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
