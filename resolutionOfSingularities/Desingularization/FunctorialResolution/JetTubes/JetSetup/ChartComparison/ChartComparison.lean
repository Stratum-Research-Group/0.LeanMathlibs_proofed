import Desingularization.FunctorialResolution.JetTubes.JetSetup.ComparisonProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TowerActions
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.mem_span_map {K' L : Type u} [Field K'] [CommRing L] [Algebra k K'] [Algebra k L] (Ψ : K' →ₐ[k] L)
    (B : Subalgebra k K') (R : Subalgebra k L) (hBR : ∀ x ∈ B, Ψ x ∈ R) {ι : Type*} [Fintype ι] (f : ι → K')
    (hf : ∀ j, Ψ (f j) ∈ R) {x : K'} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn B (Set.range f)) (t : R) (ht : (t : L) = Ψ x) :
    t ∈ Ideal.span (Set.range fun j => (⟨Ψ (f j), hf j⟩ : R)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hx
  have e : t = ∑ j, (⟨Ψ (c j), hBR _ (c j).2⟩ : R) * ⟨Ψ (f j), hf j⟩ := by
    subst hc
    apply Subtype.ext
    rw [ht]
    simp [Subalgebra.smul_def, map_sum]
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.parameter_pow_mem_span_map {K' L : Type u} [Field K'] [CommRing L] [Algebra k K'] [Algebra k L] (Ψ : K' →ₐ[k] L)
    (B : Subalgebra k K') (R : Subalgebra k L) (hBR : ∀ x ∈ B, Ψ x ∈ R) {ι : Type*} [Fintype ι] (f : ι → K')
    (hf : ∀ j, Ψ (f j) ∈ R) {t : K'} (ht : t ∈ B) (n : ℕ) (hn : t ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn B (Set.range f)) :
    ∃ m : ℕ, (⟨Ψ t, hBR t ht⟩ : R) ^ m ∈ Ideal.span (Set.range fun j => (⟨Ψ (f j), hf j⟩ : R)) :=
  ⟨n, JetSetup.ChartComparison.mem_span_map Ψ B R hBR f hf hn _ (by rw [SubmonoidClass.coe_pow, map_pow])⟩

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.parameter_pow_mem_spans {D : S.PatchAtlas} {a : Fin D.numPatches} (hPa : S.IsDescentPatch D a) :
    ∃ n : ℕ, S.tCoordinate ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (Set.range (D.fittingGenerator a)) ∧
      S.tCoordinate ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (Set.range (D.mixedGenerator a)) := by
  obtain ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩ := hPa
  obtain ⟨-, -, -, -, -, hJJ, -, -, -, -, -, hJ, hN⟩ := hP
  have hT : blowupRingToField hh 𝔞 b hb (S.normalizedChartParameter h 𝔞 b ^ n) = S.tCoordinate ^ n := by
    rw [map_pow]
    congr 1
    show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = S.tCoordinate
    rw [localizedRingToField_algebraMap, toField_parameter]
  refine ⟨n, ?_, ?_⟩
  · have h1 : S.tCoordinate ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a) := by
      rw [hJ]; exact Submodule.subset_span ⟨_, hJJ.1, hT⟩
    exact h1
  · have h1 : S.tCoordinate ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a) := by
      rw [hN]; exact Submodule.subset_span ⟨_, hJJ.2.1, hT⟩
    exact Submodule.span_mono (by rintro _ ⟨e, rfl⟩; exact ⟨Sum.inl e, rfl⟩) h1

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.parameter_pow_eq_discriminant_mul :
    ∃ y : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm,
      algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) =
        algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) (TA.embeddingData.jacobianDet g Jm) * y := by
  set δ := TA.embeddingData.jacobianDet g Jm
  set u : Localization.Away (TA.embeddingData.parameter * δ) := IsLocalization.Away.invSelf (TA.embeddingData.parameter * δ)
  set z : Localization.Away (TA.embeddingData.parameter * δ) := algebraMap (S.TubeRing i j) _ (TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) * TA.embeddingData.parameter) * u
  have hj : TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) ∈ TA.embeddingData.jacobianIdeal S.tubeLevel :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hz : z ∈ TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm := by
    simp only [EtaleCoordinateChart.ambientChartAt, EtaleCoordinateChart.ambientChart, Subalgebra.mem_restrictScalars]
    have hS : z ∈ Algebra.adjoin (S.TubeRing i j)
        ({x | ∃ y ∈ TA.embeddingData.vanishingIdeal S.innerBound, x = algebraMap (S.TubeRing i j) _ (y * δ ^ S.innerBound) * u ^ S.innerBound} ∪
         {x | ∃ y ∈ TA.embeddingData.jacobianIdeal S.tubeLevel, x = algebraMap (S.TubeRing i j) _ (y * TA.embeddingData.parameter) * u} ∪
         {x | ∃ n' ∈ TA.embeddingData.newtonIdeal S.tubeLevel, x = algebraMap (S.TubeRing i j) _ (n' * TA.embeddingData.parameter * δ ^ S.M) * u ^ (S.M + 1)}) :=
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨_, hj, rfl⟩))
    exact isIntegral_algebraMap (R := Algebra.adjoin (S.TubeRing i j) _) (x := (⟨z, hS⟩ : Algebra.adjoin (S.TubeRing i j) _))
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  have hu : algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * δ)) (TA.embeddingData.parameter * δ) * u = 1 :=
    IsLocalization.Away.mul_invSelf _
  show algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * δ)) TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) =
    algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * δ)) δ * z
  rw [map_mul] at hu
  simp only [z, map_mul, map_pow]
  calc algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * δ)) TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1)
      = algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * δ)) TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) *
          (algebraMap _ _ TA.embeddingData.parameter * algebraMap _ _ δ * u) := by rw [hu, mul_one]
    _ = _ := by ring

variable [IsDomain (S.FrameChartAlgebra TA g Jm)]

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.psi_parameter_eq (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) :
    S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate = S.tubeToFraction TA g Jm TA.embeddingData.parameter := by
  show S.coordinateFieldMap TA g Jm hu hinj (S.ambientCoordinate (Sum.inr (Sum.inl ()))) = _
  rw [show S.coordinateFieldMap TA g Jm hu hinj (S.ambientCoordinate (Sum.inr (Sum.inl ()))) =
    S.coordinatePolyMap TA g Jm hu (MvPolynomial.X (Sum.inr (Sum.inl ()))) from IsFractionRing.lift_algebraMap _ _]
  · exact MvPolynomial.aeval_X _ _
  · exact hinj

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] [IsDomain (S.FrameChartAlgebra TA g Jm)] in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.pow_mem_span_of_eq_mul {L : Type u} [CommRing L] [Algebra k L] (R : Subalgebra k L) {t d y : L}
    (ht : t ∈ R) (hd : d ∈ R) (hy : y ∈ R) (n : ℕ) (h : t ^ n = d * y) :
    (⟨t, ht⟩ : R) ^ n ∈ Ideal.span {(⟨d, hd⟩ : R)} :=
  Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext (by
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [h, mul_comm])⟩

abbrev _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.blowupToFraction : S.TubeChartAlgebra TA g Jm →+* S.FrameChartField TA g Jm :=
  (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp
    ((algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp MvPolynomial.C)

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.blowupToFraction_algebraMap (e : S.TubeRing i j) :
    JetSetup.ChartComparison.blowupToFraction S TA g Jm (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) e) = S.tubeToFraction TA g Jm e := rfl

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.blowupToFraction_mem (w : S.FrameChartAlgebra TA g Jm) (y : S.TubeChartAlgebra TA g Jm) : JetSetup.ChartComparison.blowupToFraction S TA g Jm y ∈ S.chartRing TA g Jm w :=
  AwayCovers.le_away _ _ (AlgHom.mem_range_self (S.frameChartToField TA g Jm)
    (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (MvPolynomial.C y)))

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.parameter_pow_mem_discriminant_span (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (w : S.FrameChartAlgebra TA g Jm) (hT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ∈ S.chartRing TA g Jm w) :
    ∃ n : ℕ, (⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hT⟩ : S.chartRing TA g Jm w) ^ n ∈
      Ideal.span {(⟨S.discriminantInFraction TA g Jm, S.discriminantInFraction_mem TA g Jm w⟩ : S.chartRing TA g Jm w)} :=
  (JetSetup.ChartComparison.parameter_pow_eq_discriminant_mul S TA g Jm).elim fun y hy =>
    ⟨TA.fiberData.fittingExponent + 1, JetSetup.ChartComparison.pow_mem_span_of_eq_mul _ hT (S.discriminantInFraction_mem TA g Jm w) (JetSetup.ChartComparison.blowupToFraction_mem S TA g Jm w y) _
      ((congrArg (· ^ (TA.fiberData.fittingExponent + 1)) (JetSetup.ChartComparison.psi_parameter_eq S TA g Jm hu hinj)).trans
        ((map_pow (JetSetup.ChartComparison.blowupToFraction S TA g Jm) _ _).symm.trans
          ((congrArg (JetSetup.ChartComparison.blowupToFraction S TA g Jm) hy).trans (map_mul (JetSetup.ChartComparison.blowupToFraction S TA g Jm) _ _))))⟩

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.parameter_pow_mem_generators (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (D : S.PatchAtlas) (hG : D.IsAdmissible) (a : Fin D.numPatches) (hPa : S.IsDescentPatch D a) (w : S.FrameChartAlgebra TA g Jm)
    (hD0 : ∀ x ∈ D.blowupChart a, S.coordinateFieldMap TA g Jm hu hinj x ∈ S.chartRing TA g Jm w) :
    (∃ n : ℕ, (⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩ : S.chartRing TA g Jm w) ^ n ∈
      Ideal.span (Set.range fun j =>
        (⟨S.coordinateFieldMap TA g Jm hu hinj (D.fittingGenerator a j), hD0 _ (hG.fittingGenerator_mem a j)⟩ : S.chartRing TA g Jm w))) ∧
    (∃ n : ℕ, (⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩ : S.chartRing TA g Jm w) ^ n ∈
      Ideal.span (Set.range fun e =>
        (⟨S.coordinateFieldMap TA g Jm hu hinj (D.mixedGenerator a e), hD0 _ (ChartSubalgebras.selected_mem_base D hG a e)⟩ : S.chartRing TA g Jm w))) := by
  refine (JetSetup.ChartComparison.parameter_pow_mem_spans S hPa).elim fun n hn => ⟨?_, ?_⟩
  · exact JetSetup.ChartComparison.parameter_pow_mem_span_map (S.coordinateFieldMap TA g Jm hu hinj) (D.blowupChart a) (S.chartRing TA g Jm w) hD0 (D.fittingGenerator a) _
      (ChartSubalgebras.parameter_mem_base D a) n hn.1
  · exact JetSetup.ChartComparison.parameter_pow_mem_span_map (S.coordinateFieldMap TA g Jm hu hinj) (D.blowupChart a) (S.chartRing TA g Jm w) hD0 (D.mixedGenerator a) _
      (ChartSubalgebras.parameter_mem_base D a) n hn.2

end

theorem chart_comparison (D : S.PatchAtlas) (hPt : S.ChartNormComparison D) (hX : S.ChartSubalgebraComparison D) : S.ChartComparisonProperty D :=
  fun hL hG hF hC _ _ _ _ _ _ hi hj TA g Jm hg _ hu hinj a hPa w hw hf hhc hbc =>
    ⟨fun hD0 => ⟨(JetSetup.ChartComparison.parameter_pow_mem_generators S TA g Jm hu hinj D hG a hPa w hD0).1,
      (JetSetup.ChartComparison.parameter_pow_mem_generators S TA g Jm hu hinj D hG a hPa w hD0).2,
      JetSetup.ChartComparison.parameter_pow_mem_discriminant_span S TA g Jm hu hinj w _,
      (hPt hL hG hF hC hi hj TA g Jm hg hu hinj a hPa w hw hf hhc hbc hD0).1,
      (hPt hL hG hF hC hi hj TA g Jm hg hu hinj a hPa w hw hf hhc hbc hD0).2⟩,
    hX hL hG hF hC hi hj TA g Jm hg hu hinj a hPa w hw hf hhc hbc⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
