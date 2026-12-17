import Desingularization.FunctorialResolution.JetTubes.ChartComparisonAlgebra.ChartSubalgebraComparison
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
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace ChartComparisonAlgebra

private theorem range_subtype_eq {k L : Type u} [Field k] [Field L] [Algebra k L] (P : Subalgebra k L) {ι : Type*} (f : ι → L)
    (hf : ∀ i, f i ∈ P) : Set.range (fun i => (⟨f i, hf i⟩ : P)) = {p : P | (p : L) ∈ Set.range f} := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩

section

variable {k : Type u} [Field k] {B : Type u} {cB : CommRing B} {iB : Algebra k B} {F : @GenericallySmoothFamily k _ B cB iB}
  {A' : Type u} {cA : CommRing A'} {iA : Algebra k A'} (E : @EtaleCoordinateChart k _ B cB iB F A' cA iA)

private theorem isIntegral_of_mem {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) {z : A}
    (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (x := (⟨z, hz⟩ : S))

private theorem chart_jacobian_divisible {N M₄ M : ℕ} (δ : A') {x : A'} (hx : x ∈ E.jacobianIdeal N) :
    ∃ b : E.ambientChart N M₄ M δ, b * algebraMap A' _ δ = algebraMap A' _ x := by
  refine ⟨⟨algebraMap A' (Localization.Away (E.parameter * δ)) (x * E.parameter) * IsLocalization.Away.invSelf (E.parameter * δ), ?_⟩, Subtype.ext ?_⟩
  · simp only [EtaleCoordinateChart.ambientChart]
    refine (Subalgebra.mem_restrictScalars A').2 ((mem_integralClosure_iff _ _).2 ?_)
    exact isIntegral_of_mem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  have hu1 : algebraMap A' (Localization.Away (E.parameter * δ)) (E.parameter * δ) * IsLocalization.Away.invSelf (E.parameter * δ) = 1 :=
    IsLocalization.Away.mul_invSelf _
  show algebraMap A' (Localization.Away (E.parameter * δ)) (x * E.parameter) * IsLocalization.Away.invSelf (E.parameter * δ) *
    algebraMap A' _ δ = algebraMap A' _ x
  rw [map_mul] at hu1 ⊢
  linear_combination (algebraMap A' (Localization.Away (E.parameter * δ)) x) * hu1

private theorem chart_tubeIdeal_divisible {N M₄ M : ℕ} (δ : A') {x : A'} (hx : x ∈ E.newtonIdeal N) :
    ∃ b : E.ambientChart N M₄ M δ, b * (algebraMap A' _ E.parameter ^ M * algebraMap A' _ δ) = algebraMap A' _ x := by
  refine ⟨⟨algebraMap A' (Localization.Away (E.parameter * δ)) (x * E.parameter * δ ^ M) *
      IsLocalization.Away.invSelf (E.parameter * δ) ^ (M + 1), ?_⟩, Subtype.ext ?_⟩
  · simp only [EtaleCoordinateChart.ambientChart]
    refine (Subalgebra.mem_restrictScalars A').2 ((mem_integralClosure_iff _ _).2 ?_)
    exact isIntegral_of_mem _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  have hu1 : algebraMap A' (Localization.Away (E.parameter * δ)) (E.parameter * δ) * IsLocalization.Away.invSelf (E.parameter * δ) = 1 :=
    IsLocalization.Away.mul_invSelf _
  show algebraMap A' (Localization.Away (E.parameter * δ)) (x * E.parameter * δ ^ M) *
    IsLocalization.Away.invSelf (E.parameter * δ) ^ (M + 1) * (algebraMap A' _ E.parameter ^ M * algebraMap A' _ δ) =
      algebraMap A' _ x
  have h2 : (algebraMap A' (Localization.Away (E.parameter * δ)) (E.parameter * δ) * IsLocalization.Away.invSelf (E.parameter * δ)) ^ (M + 1) = 1 := by
    rw [hu1, one_pow]
  simp only [map_mul, map_pow] at h2 ⊢
  linear_combination (algebraMap A' (Localization.Away (E.parameter * δ)) x) * h2

end
section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}
  {L : Type u} [Field L] [Algebra k L]

private theorem inv_map_mem_of_isUnit {B : Type u} [CommRing B] (ι : B →+* L) (R : Subalgebra k L) (hR : ∀ b, ι b ∈ R)
    {x : B} (hx : IsUnit x) : (ι x)⁻¹ ∈ R := by
  have h1 : ι x * ι ↑hx.unit⁻¹ = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
  rw [inv_eq_of_mul_eq_one_right h1]
  exact hR _

private theorem norm_comparison_of_divisibility (R : Subalgebra k L) {T' : L} (hT : T' ∈ R) (hT0 : T' ≠ 0) (M : ℕ) {δ : L} (hδR : δ ∈ R)
    (hδ0 : δ ≠ 0) {Jac NNN : Set L} (hδJ : δ ∈ Jac) (hdivJ : ∀ x ∈ Jac, x / δ ∈ R)
    (hdivN : ∀ x ∈ NNN, x / (T' ^ M * δ) ∈ R) {ιJ ιN : Type} (fJ : ιJ → L) (hfJ : ∀ i, fJ i ∈ R) (fN : ιN → L)
    (hfN : ∀ i, fN i ∈ R)
    (hJ : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ R ⟨T', hT⟩,
      supNorm y (Ideal.span {p : R | (p : L) ∈ Set.range fJ} : Set R) = supNorm y (Ideal.span {p : R | (p : L) ∈ Jac} : Set R))
    (hN : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ R ⟨T', hT⟩,
      supNorm y (Ideal.span {p : R | (p : L) ∈ Set.range fN} : Set R) =
        supNorm y (Ideal.span {p : R | (p : L) ∈ NNN ∪ (fun x => T' ^ M * x) '' Jac} : Set R)) :
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ R ⟨T', hT⟩,
      supNorm y (Ideal.span (Set.range fun i => (⟨fJ i, hfJ i⟩ : R)) : Set R) =
        supNorm y (Ideal.span {(⟨δ, hδR⟩ : R)} : Set R)) ∧
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ R ⟨T', hT⟩,
      supNorm y (Ideal.span (Set.range fun i => (⟨fN i, hfN i⟩ : R)) : Set R) =
        supNorm y (Ideal.span {(⟨T', hT⟩ : R) ^ M * ⟨δ, hδR⟩} : Set R)) := by
  have hTδ0 : T' ^ M * δ ≠ 0 := mul_ne_zero (pow_ne_zero _ hT0) hδ0
  refine ⟨fun κ _ _ hκ y => ?_, fun κ _ _ hκ y => ?_⟩
  · rw [range_subtype_eq R fJ hfJ, hJ κ hκ y, span_eq_singleton_of_divides R Jac hδR hδJ hdivJ hδ0]
  · rw [range_subtype_eq R fN hfN, hN κ hκ y,
      span_eq_singleton_of_divides R _ ((⟨T', hT⟩ : R) ^ M * ⟨δ, hδR⟩).2 (Or.inr ⟨δ, hδJ, rfl⟩) ?_ hTδ0]
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · exact hdivN _ hx
    · show T' ^ M * x / (T' ^ M * δ) ∈ R
      rw [mul_div_mul_left _ _ (pow_ne_zero _ hT0)]
      exact hdivJ x hx
end

private theorem div_mem_of_mul_eq {k L : Type u} [Field k] [Field L] [Algebra k L] (R : Subalgebra k L) {a c d : L}
    (hd : d ≠ 0) (h : c * d = a) (hc : c ∈ R) : a / d ∈ R := by
  rw [← h, mul_div_cancel_right₀ _ hd]
  exact hc

private theorem eq_of_parameter_eq {L : Type u} [Field L] {a c d t t' : L} (M : ℕ) (h : c * (t' ^ M * d) = a) (ht : t = t') :
    c * (t ^ M * d) = a := by
  rw [ht]
  exact h

end ChartComparisonAlgebra

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

variable {S} in
private abbrev ChartComparison.blowupToFractionField [IsDomain (S.FrameChartAlgebra TA g Jm)] : S.TubeChartAlgebra TA g Jm →+* S.FrameChartField TA g Jm :=
  (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp
    ((algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp MvPolynomial.C)

private theorem ChartComparison.blowupToFractionField_mem [IsDomain (S.FrameChartAlgebra TA g Jm)] (w : S.FrameChartAlgebra TA g Jm) (b : S.TubeChartAlgebra TA g Jm) :
    ChartComparison.blowupToFractionField TA g Jm b ∈ S.chartRing TA g Jm w :=
  AwayCovers.le_away _ _ (AlgHom.mem_range_self (S.frameChartToField TA g Jm)
    (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (MvPolynomial.C b)))

private theorem ChartComparison.jacobian_eq_mul_discriminant [IsDomain (S.FrameChartAlgebra TA g Jm)] {x : S.TubeRing i j} (hx : x ∈ TA.embeddingData.jacobianIdeal S.tubeLevel) :
    ∃ b : S.TubeChartAlgebra TA g Jm, ChartComparison.blowupToFractionField TA g Jm b * S.discriminantInFraction TA g Jm = S.tubeToFraction TA g Jm x :=
  (ChartComparisonAlgebra.chart_jacobian_divisible TA.embeddingData (TA.embeddingData.jacobianDet g Jm) hx).elim fun b hb => ⟨b, by
    have h := congrArg (ChartComparison.blowupToFractionField TA g Jm) hb
    rw [map_mul] at h
    exact h⟩

private theorem ChartComparison.tubeIdeal_eq_mul_discriminant [IsDomain (S.FrameChartAlgebra TA g Jm)] {x : S.TubeRing i j} (hx : x ∈ TA.embeddingData.newtonIdeal S.tubeLevel) :
    ∃ b : S.TubeChartAlgebra TA g Jm, ChartComparison.blowupToFractionField TA g Jm b * (S.tubeToFraction TA g Jm TA.embeddingData.parameter ^ S.M * S.discriminantInFraction TA g Jm) =
      S.tubeToFraction TA g Jm x :=
  (ChartComparisonAlgebra.chart_tubeIdeal_divisible TA.embeddingData (TA.embeddingData.jacobianDet g Jm) hx).elim fun b hb => ⟨b, by
    have h := congrArg (ChartComparison.blowupToFractionField TA g Jm) hb
    have e1 := map_mul (ChartComparison.blowupToFractionField TA g Jm) b (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) TA.embeddingData.parameter ^ S.M *
      algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) (TA.embeddingData.jacobianDet g Jm))
    have e2 := map_mul (ChartComparison.blowupToFractionField TA g Jm) (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) TA.embeddingData.parameter ^ S.M)
      (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) (TA.embeddingData.jacobianDet g Jm))
    have e3 := map_pow (ChartComparison.blowupToFractionField TA g Jm) (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) TA.embeddingData.parameter) S.M
    exact (congrArg (ChartComparison.blowupToFractionField TA g Jm b * ·) (e2.trans (congrArg (· * _) e3))).symm.trans (e1.symm.trans h)⟩

variable {S} in
private theorem ChartComparison.norm_comparison_of_generators {D : S.PatchAtlas} (hGen : S.GeneratorComparison D) (h62 : S.SmoothChartsExist) (hG : D.IsAdmissible)
    (hF : D.AllPatchesStandardOrTrivial) (hC : D.IsCovering) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
    (hg : ∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (a : Fin D.numPatches) (hPa : S.IsDescentPatch D a) (w : S.FrameChartAlgebra TA g Jm)
    (hf : (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w) :
    S.NormComparisonAt TA g Jm hu hinj D hG a w := by
  intro hD0
  have hDet := ChartComparisonAlgebra.inv_map_mem_of_isUnit (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) (S.chartRing TA g Jm w)
    (fun b => AwayCovers.le_away _ _ (AlgHom.mem_range_self (S.frameChartToField TA g Jm) b))
    (IsLocalization.Away.algebraMap_isUnit (S := S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)))
  have hB := hGen h62 hG hF hC hi hj TA g Jm hg hu hinj a hPa (S.chartRing TA g Jm w)
    (fun e => AwayCovers.le_away _ _ (AlgHom.mem_range_self (S.frameChartToField TA g Jm) (S.toFrameChartAlgebra TA g Jm e)))
    (fun z => AwayCovers.le_away _ _ (AlgHom.mem_range_self (S.frameChartToField TA g Jm) (S.frameVariable TA g Jm z))) hDet hf hD0
  have hTe := ChartComparison.psi_parameter_property S TA g Jm hu hinj
  have hT0 : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ≠ 0 := (map_ne_zero _).2 S.parameter_ne_zero
  have hTJ : TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) ∈ TA.embeddingData.jacobianIdeal S.tubeLevel := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hδJ : TA.embeddingData.jacobianDet g Jm ∈ TA.embeddingData.jacobianIdeal S.tubeLevel :=
    Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨g, hg, Jm, rfl⟩))
  have hδ0 : S.discriminantInFraction TA g Jm ≠ 0 := fun h0 => (ChartComparison.jacobian_eq_mul_discriminant S TA g Jm hTJ).elim fun b hb =>
    pow_ne_zero (TA.fiberData.fittingExponent + 1) hT0 (by
      calc S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ^ (TA.fiberData.fittingExponent + 1) = S.tubeToFraction TA g Jm TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) :=
            congrArg (· ^ (TA.fiberData.fittingExponent + 1)) hTe
        _ = S.tubeToFraction TA g Jm (TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1)) := (map_pow _ _ _).symm
        _ = ChartComparison.blowupToFractionField TA g Jm b * S.discriminantInFraction TA g Jm := hb.symm
        _ = 0 := (congrArg (ChartComparison.blowupToFractionField TA g Jm b * ·) h0).trans (mul_zero _))
  have hdivJ : ∀ x ∈ S.tubeToFraction TA g Jm '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j)),
      x / S.discriminantInFraction TA g Jm ∈ S.chartRing TA g Jm w := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ChartComparison.jacobian_eq_mul_discriminant S TA g Jm hx).elim fun b hb =>
      ChartComparisonAlgebra.div_mem_of_mul_eq _ hδ0 hb (ChartComparison.blowupToFractionField_mem S TA g Jm w b)
  have hTδ0 : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ^ S.M * S.discriminantInFraction TA g Jm ≠ 0 := mul_ne_zero (pow_ne_zero _ hT0) hδ0
  have hdivN : ∀ x ∈ S.tubeToFraction TA g Jm '' (TA.embeddingData.newtonIdeal S.tubeLevel : Set (S.TubeRing i j)),
      x / (S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ^ S.M * S.discriminantInFraction TA g Jm) ∈ S.chartRing TA g Jm w := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ChartComparison.tubeIdeal_eq_mul_discriminant S TA g Jm hx).elim fun b hb =>
      ChartComparisonAlgebra.div_mem_of_mul_eq _ hTδ0 (ChartComparisonAlgebra.eq_of_parameter_eq S.M hb hTe) (ChartComparison.blowupToFractionField_mem S TA g Jm w b)
  exact ChartComparisonAlgebra.norm_comparison_of_divisibility (S.chartRing TA g Jm w) (hD0 _ (ChartSubalgebras.parameter_mem_base D a)) hT0 S.M (S.discriminantInFraction_mem TA g Jm w) hδ0
    (Set.mem_image_of_mem (S.tubeToFraction TA g Jm) hδJ) hdivJ hdivN _ (fun j => hD0 _ (hG.fittingGenerator_mem a j)) _ (fun e => hD0 _ (ChartSubalgebras.selected_mem_base D hG a e))
    hB.2.1 hB.2.2

end

variable {S} in
theorem chart_norm_comparison {D : S.PatchAtlas} (hGen : S.GeneratorComparison D) : S.ChartNormComparison D := by
  intro h62 hG hF hC i j a' b' h₁ h₂ hi hj TA g Jm hg _ hu hinj a hPa w _ hf _ _
  exact ChartComparison.norm_comparison_of_generators TA g Jm hGen h62 hG hF hC hi hj hg hu hinj a hPa w hf

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
