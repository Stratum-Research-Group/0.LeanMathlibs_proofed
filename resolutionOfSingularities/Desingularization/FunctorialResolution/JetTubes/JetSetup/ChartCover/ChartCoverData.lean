import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameChartsInFractionField
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubePointsLocallyInFiber
import Desingularization.FunctorialResolution.JetTubes.JetSetup.IntegrallyClosedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StandardPatches
import Desingularization.FunctorialResolution.GeneralLinearTorsor.GenericMatrix
import Desingularization.Statements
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

namespace ChartCover

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂)

abbrev unitElement (i j : Fin S.jetData.rank) : S.TubeRing i j := algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)

abbrev frameElement (i j : Fin S.jetData.rank) (l : Fin S.jetData.rank) : S.TubeRing i j :=
  algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))

lemma exists_inverse_mod_tubeIdeal : ∃ a : S.TubeRing i j, (unitElement S i j * a - 1) ^ S.innerBound ∈ TA.embeddingData.vanishingIdeal S.innerBound := by
  have hu : IsUnit (TA.embeddingData.restriction (unitElement S i j)) := by
    show IsUnit (TA.embeddingData.restriction (algebraMap _ (S.TubeRing i j) (MvPolynomial.C S.f)))
    rw [TA.embeddingData_map]
    simp only [chartPolynomialEval, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact S.isUnit_jetLift_f.map _
  obtain ⟨v, hv⟩ := hu
  obtain ⟨a, ha⟩ := TA.embeddingData.surjective_mod_parameter (↑v⁻¹)
  refine ⟨a, ?_⟩
  have h1 : TA.embeddingData.restriction (unitElement S i j * a - 1) =
      -(↑v * (↑v⁻¹ - TA.embeddingData.restriction a)) := by
    rw [map_sub, map_mul, map_one, ← hv, mul_sub, Units.mul_inv]
    ring
  have h2 : TA.embeddingData.restriction (unitElement S i j * a - 1) ∈ Ideal.span {TA.fiberData.parameter} := by
    rw [h1]
    exact neg_mem (Ideal.mul_mem_left _ _ ha)
  show TA.embeddingData.restriction ((unitElement S i j * a - 1) ^ S.innerBound) ∈
    Ideal.span {TA.fiberData.parameter ^ S.innerBound}
  rw [map_pow, Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp h2) _

structure ChartData (B : Type u) [CommRing B] [Algebra k B] where
  hom : S.TubeRing i j →+* B
  hom_tubeIdeal_mem : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound, hom x ∈ Ideal.span {hom TA.embeddingData.parameter ^ S.innerBound}
  hom_algebraMap : ∀ c : k, hom (algebraMap k (S.TubeRing i j) c) = algebraMap k B c
  frame : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B
  scale : B
  isUnit_scale_mul_det : IsUnit (scale * frame.det)
  shift : Fin S.L → B

variable {S TA} {B : Type u} [CommRing B] [Algebra k B] (d : ChartData S TA B)

theorem unitElement_not_mem_of_parameter_mem (𝔪 : Ideal B) [h𝔪 : 𝔪.IsPrime] (hT : d.hom TA.embeddingData.parameter ∈ 𝔪) : d.hom (unitElement S i j) ∉ 𝔪 := by
  intro hu
  obtain ⟨a, ha⟩ := exists_inverse_mod_tubeIdeal S TA
  have h := d.hom_tubeIdeal_mem _ ha
  have hN : 0 < S.innerBound := by
    have := S.consts.1
    omega
  have hspan : Ideal.span {d.hom TA.embeddingData.parameter ^ S.innerBound} ≤ 𝔪 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (𝔪.pow_mem_of_mem hT _ hN)
  rw [map_pow] at h
  have h2 := h𝔪.mem_of_pow_mem _ (hspan h)
  rw [map_sub, map_mul, map_one] at h2
  have h3 := 𝔪.sub_mem (𝔪.mul_mem_right (d.hom a) hu) h2
  rw [sub_sub_cancel] at h3
  exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr h3)

def constantMap : powerSubalgebra k Q.baseIdeal q →ₐ[k] B :=
  { toRingHom := d.hom.comp ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)
    commutes' := fun c => d.hom_algebraMap c }

lemma constantMap_apply (c : powerSubalgebra k Q.baseIdeal q) :
    constantMap d c = d.hom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) := rfl

variable {s : B}

lemma isUnit_scale_det_unit (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) : IsUnit (algebraMap B (Localization.Away s) d.scale * (d.frame.map (algebraMap B (Localization.Away s))).det *
    ((IsScalarTower.toAlgHom k B (Localization.Away s)).comp (constantMap d)) S.f) := by
  have h1 := d.isUnit_scale_mul_det.map (algebraMap B (Localization.Away s))
  rw [map_mul, RingHom.map_det] at h1
  exact h1.mul hf

def fractionMap (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →ₐ[k] Localization.Away s :=
  GeneralLinearTorsor.liftTriple ((IsScalarTower.toAlgHom k B (Localization.Away s)).comp (constantMap d))
    (d.frame.map (algebraMap B (Localization.Away s))) (algebraMap B (Localization.Away s) d.scale) (isUnit_scale_det_unit d hf)

abbrev frameCoordinates (s : B) : Fin S.jetData.rank → Localization.Away s :=
  Matrix.vecMul (fun l => algebraMap B (Localization.Away s) (d.hom (frameElement S i j l))) (d.frame.map (algebraMap B _))

def coordinateMap (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) : S.ParameterRing →ₐ[k] Localization.Away s :=
  { toRingHom := MvPolynomial.eval₂Hom (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.fractionMap d hf).toRingHom (fun o => match o with
      | none => algebraMap B (Localization.Away s) (d.hom TA.embeddingData.parameter)
      | some (Sum.inl a) => algebraMap B (Localization.Away s) (d.shift a)
      | some (Sum.inr b) => frameCoordinates d s b)
    commutes' := fun c => by
      show MvPolynomial.eval₂Hom _ _ (algebraMap k S.ParameterRing c) = _
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C]
      exact (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.fractionMap d hf).commutes c }

lemma coordinateMap_C (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) : coordinateMap d hf (MvPolynomial.C z) = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.fractionMap d hf z := by
  exact MvPolynomial.eval₂_C _ _ _

lemma coordinateMap_parameter (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) : coordinateMap d hf (MvPolynomial.X none) = algebraMap B (Localization.Away s) (d.hom TA.embeddingData.parameter) := by
  exact MvPolynomial.eval₂_X _ _ _

lemma coordinateMap_shift (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) (a : Fin S.L) :
    coordinateMap d hf (MvPolynomial.X (some (Sum.inl a))) = algebraMap B (Localization.Away s) (d.shift a) := by
  exact MvPolynomial.eval₂_X _ _ _

lemma coordinateMap_frame (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) (b : Fin S.jetData.rank) : coordinateMap d hf (MvPolynomial.X (some (Sum.inr b))) = frameCoordinates d s b := by
  exact MvPolynomial.eval₂_X _ _ _

lemma fractionMap_C (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) (c : powerSubalgebra k Q.baseIdeal q) :
    _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.fractionMap d hf (algebraMap (GeneralLinearTorsor.MatrixPolynomialRing (powerSubalgebra k Q.baseIdeal q) S.jetData.rank) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.C c)) =
      algebraMap B (Localization.Away s) (constantMap d c) := by
  exact (GeneralLinearTorsor.liftTriple_algebraMap _ _ _ _ _).trans (MvPolynomial.eval₂_C _ _ _)

lemma fractionMap_scale (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.fractionMap d hf (algebraMap (GeneralLinearTorsor.MatrixPolynomialRing (powerSubalgebra k Q.baseIdeal q) S.jetData.rank) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)
    (MvPolynomial.X none)) = algebraMap B (Localization.Away s) d.scale := by
  exact (GeneralLinearTorsor.liftTriple_algebraMap _ _ _ _ _).trans (MvPolynomial.eval₂_X _ _ _)

lemma fractionMap_frame (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) (a b : Fin S.jetData.rank) : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.fractionMap d hf (algebraMap (GeneralLinearTorsor.MatrixPolynomialRing (powerSubalgebra k Q.baseIdeal q) S.jetData.rank)
    (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X (some (a, b)))) = algebraMap B (Localization.Away s) (d.frame a b) := by
  exact (GeneralLinearTorsor.liftTriple_algebraMap _ _ _ _ _).trans (MvPolynomial.eval₂_X _ _ _)

end ChartCover

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
