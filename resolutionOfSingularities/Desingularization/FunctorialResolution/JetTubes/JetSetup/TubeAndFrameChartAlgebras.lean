import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.Defs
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

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

abbrev TubeChartAlgebra : Type u := TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm

abbrev algebraTubeChartAlgebra : Algebra k (S.TubeChartAlgebra TA g Jm) :=
  ((algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm)).comp (algebraMap k (S.TubeRing i j))).toAlgebra

attribute [local instance] algebraTubeChartAlgebra

abbrev FrameChartAlgebra : Type u := Localization.Away (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))

abbrev algebraFrameChartAlgebra : Algebra k (S.FrameChartAlgebra TA g Jm) :=
  ((algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp
    (MvPolynomial.C.comp (algebraMap k (S.TubeChartAlgebra TA g Jm)))).toAlgebra

attribute [local instance] algebraFrameChartAlgebra

abbrev toFrameChartAlgebra : S.TubeRing i j →+* S.FrameChartAlgebra TA g Jm :=
  (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp
    (MvPolynomial.C.comp (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm)))

abbrev frameVariable (z : S.FrameVariables) : S.FrameChartAlgebra TA g Jm :=
  algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (MvPolynomial.X z)

abbrev tubeParameter : S.FrameChartAlgebra TA g Jm := S.toFrameChartAlgebra TA g Jm TA.embeddingData.parameter

abbrev frameFactor : S.FrameChartAlgebra TA g Jm :=
  S.toFrameChartAlgebra TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f))

abbrev tubeCoordinate (l : Fin S.jetData.rank) : S.FrameChartAlgebra TA g Jm :=
  S.toFrameChartAlgebra TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))

abbrev FrameChartField : Type u := FractionRing (S.FrameChartAlgebra TA g Jm)

def frameChartPolyEval : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) →+* S.FrameChartField TA g Jm :=
  MvPolynomial.eval₂Hom ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp ((S.toFrameChartAlgebra TA g Jm).comp
      ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)))
    (fun o => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (match o with
      | none => S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))
      | some (a, b) => S.frameVariable TA g Jm (Sum.inl (a, b))))

def FrameDenominatorIsUnit : Prop :=
  IsUnit (S.frameChartPolyEval TA g Jm ((MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) *
    (Matrix.of fun a b : Fin S.jetData.rank => (MvPolynomial.X (some (a, b)) :
      MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det * MvPolynomial.C S.f))

def frameChartRingLift (hu : S.FrameDenominatorIsUnit TA g Jm) : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.FrameChartField TA g Jm :=
  IsLocalization.Away.lift _ hu

def coordinateImage (hu : S.FrameDenominatorIsUnit TA g Jm) : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → S.FrameChartField TA g Jm :=
  letI : CommRing (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) := inferInstance
  letI frameRing : CommRing (S.FrameChartAlgebra TA g Jm) := inferInstance
  letI : AddCommMonoid (S.FrameChartAlgebra TA g Jm) := frameRing.toAddCommMonoid
  letI fieldRing : CommRing (S.FrameChartField TA g Jm) := inferInstance
  letI : AddCommMonoid (S.FrameChartField TA g Jm) := fieldRing.toAddCommMonoid
  let toField : S.FrameChartAlgebra TA g Jm →+* S.FrameChartField TA g Jm := algebraMap _ _
  let lift : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f
      →+* S.FrameChartField TA g Jm := S.frameChartRingLift TA g Jm hu
  Sum.elim
    (fun l : Fin S.L => fieldRing.add (lift.toFun (S.coefficientMap (MvPolynomial.X l)))
      (toField.toFun (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l)))))
    (Sum.elim (fun _ : Unit => toField.toFun (S.tubeParameter TA g Jm))
      (fun j' : Fin S.jetData.rank => toField.toFun
        (∑ l : Fin S.jetData.rank, S.tubeCoordinate TA g Jm l *
          S.frameVariable TA g Jm (Sum.inl (l, j')))))

def coordinatePolyMap (hu : S.FrameDenominatorIsUnit TA g Jm) : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k →ₐ[k] S.FrameChartField TA g Jm :=
  MvPolynomial.aeval (S.coordinateImage TA g Jm hu)

def coordinateFieldMap [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) :
    S.AmbientFunctionField →ₐ[k] S.FrameChartField TA g Jm :=
  IsFractionRing.liftAlgHom hinj

def awayToFractionField [IsDomain (S.FrameChartAlgebra TA g Jm)] {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0) :
    Localization.Away s →ₐ[k] S.FrameChartField TA g Jm :=
  IsLocalization.liftAlgHom (M := Submonoid.powers s) (f := IsScalarTower.toAlgHom k (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm))
    (by rintro ⟨_, n, rfl⟩; exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs))).isUnit)

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
theorem away_lift_injective_of_isFractionRing {B F : Type u} [CommRing B] [IsDomain B] [CommRing F] [Algebra B F] [IsFractionRing B F]
    {s : B} (f : Localization.Away s →+* F) (hf : ∀ b, f (algebraMap B _ b) = algebraMap B F b) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  have hspec := IsLocalization.mk'_spec (Localization.Away s) b m
  have hb : algebraMap B F b = 0 := by
    rw [← hf, ← hspec, map_mul, hx, zero_mul]
  have hb0 : b = 0 := IsFractionRing.injective B F (by rw [hb, map_zero])
  subst hb0
  exact IsLocalization.mk'_zero m

theorem awayToFractionField_algebraMap [IsDomain (S.FrameChartAlgebra TA g Jm)] {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0) (b : S.FrameChartAlgebra TA g Jm) :
    S.awayToFractionField TA g Jm hs (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s) b) =
      algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) b := by
  exact IsLocalization.lift_eq _ _

theorem awayToFractionField_injective [IsDomain (S.FrameChartAlgebra TA g Jm)] {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0) :
    Function.Injective (S.awayToFractionField TA g Jm hs) := by
  exact away_lift_injective_of_isFractionRing (B := S.FrameChartAlgebra TA g Jm) (F := S.FrameChartField TA g Jm)
    (S.awayToFractionField TA g Jm hs).toRingHom (fun b => S.awayToFractionField_algebraMap TA g Jm hs b)

def subalgebraToLocalization [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (R : Subalgebra k S.AmbientFunctionField) {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0)
    (hR : ∀ x ∈ R, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range) : R →ₐ[k] Localization.Away s :=
  ((AlgEquiv.ofInjective (S.awayToFractionField TA g Jm hs) (S.awayToFractionField_injective TA g Jm hs)).symm.toAlgHom).comp
    (((S.coordinateFieldMap TA g Jm hu hinj).comp R.val).codRestrict _ (fun x => hR x x.2))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
