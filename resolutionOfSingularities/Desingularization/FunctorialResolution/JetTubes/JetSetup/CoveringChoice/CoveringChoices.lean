import Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterPatches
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

structure CoveringChoice (Hm : S.AmbientFunctionField → Prop) where
  polynomials : Finset (MvPolynomial (Fin S.L) k)
  polynomial_mem : ∀ h ∈ polynomials, h ∈ S.quotientIdealA
  embed_polynomial_ne_zero : ∀ h ∈ polynomials, S.baseEmbedding h ≠ 0
  polynomial_satisfies : ∀ h ∈ polynomials, Hm (S.baseEmbedding h)
  firstIdeal : ∀ h : MvPolynomial (Fin S.L) k, Ideal (S.DilatationPolynomialRing h)
  secondIdeal : ∀ h : MvPolynomial (Fin S.L) k, Ideal (S.DilatationPolynomialRing h)
  localizerSets : ∀ h : MvPolynomial (Fin S.L) k, Finset (S.DilatationPolynomialRing h)
  parameter_pow_mem_first_ideal : ∀ h ∈ polynomials, S.chartParameter h ^ S.innerBound ∈ firstIdeal h
  blowup_chart_characterization : ∀ h ∈ polynomials, ∀ φ', S.IsCoordinateCompatible h φ' → S.BlowupChartCharacterizesFrameLocus h φ' (firstIdeal h) (secondIdeal h)
  localizers_subset_second_ideal : ∀ h ∈ polynomials, ((localizerSets h : Finset (S.DilatationPolynomialRing h)) : Set (S.DilatationPolynomialRing h)) ⊆ secondIdeal h
  localizer_satisfies : ∀ h (hh : h ∈ polynomials), ∀ b ∈ localizerSets h, Hm (toField (embed_polynomial_ne_zero h hh) b)
  second_ideal_le_radical : ∀ h ∈ polynomials, secondIdeal h ≤ (Ideal.span ((localizerSets h : Finset (S.DilatationPolynomialRing h)) : Set (S.DilatationPolynomialRing h))).radical
  chartMap : ∀ h : MvPolynomial (Fin S.L) k, h ∈ polynomials → (S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
  chart_map_spec : ∀ h (hh : h ∈ polynomials), S.IsCoordinateCompatible h (chartMap h hh)
  exponent : ∀ h (_ : h ∈ polynomials) (b : S.DilatationPolynomialRing h), b ∈ localizerSets h → ℕ
  leftIdeal : ∀ h (_ : h ∈ polynomials) (b : S.DilatationPolynomialRing h), b ∈ localizerSets h → Ideal (S.normalizedChart h (firstIdeal h) b)
  rightIdeal : ∀ h (_ : h ∈ polynomials) (b : S.DilatationPolynomialRing h), b ∈ localizerSets h → Ideal (S.normalizedChart h (firstIdeal h) b)
  ideals_property : ∀ h (hh : h ∈ polynomials) (b : S.DilatationPolynomialRing h) (hb : b ∈ localizerSets h),
    S.IsFittingIdealPair h (chartMap h hh) (firstIdeal h) b (exponent h hh b hb) (leftIdeal h hh b hb) (rightIdeal h hh b hb)

variable {S}

namespace CoveringChoice

variable {Hm : S.AmbientFunctionField → Prop} (C : S.CoveringChoice Hm)

def parametersAt (h : MvPolynomial (Fin S.L) k) (hh : h ∈ C.polynomials) (b : S.DilatationPolynomialRing h) (hb : b ∈ C.localizerSets h)
    (hb0 : toField (C.embed_polynomial_ne_zero h hh) b ≠ 0) : S.PatchParameters :=
  ⟨h, C.embed_polynomial_ne_zero h hh, C.chartMap h hh, C.firstIdeal h, C.secondIdeal h, b, hb0, C.exponent h hh b hb, C.leftIdeal h hh b hb, C.rightIdeal h hh b hb, C.polynomial_mem h hh,
    C.chart_map_spec h hh, C.parameter_pow_mem_first_ideal h hh, C.blowup_chart_characterization h hh, C.localizers_subset_second_ideal h hh hb, C.ideals_property h hh b hb⟩

open Classical in
def patchOption (h : MvPolynomial (Fin S.L) k) (hh : h ∈ C.polynomials) (b : S.DilatationPolynomialRing h) (hb : b ∈ C.localizerSets h) : Option S.PatchParameters :=
  if hb0 : toField (C.embed_polynomial_ne_zero h hh) b = 0 then none else some (C.parametersAt h hh b hb hb0)

def patchListAt (h : MvPolynomial (Fin S.L) k) (hh : h ∈ C.polynomials) : List S.PatchParameters :=
  (C.localizerSets h).attach.toList.filterMap (fun y => C.patchOption h hh y.1 y.2)

theorem patchOption_eq (h : MvPolynomial (Fin S.L) k) (hh : h ∈ C.polynomials) (b : S.DilatationPolynomialRing h) (hb : b ∈ C.localizerSets h)
    (hb0 : toField (C.embed_polynomial_ne_zero h hh) b ≠ 0) : C.patchOption h hh b hb = some (C.parametersAt h hh b hb hb0) := by
  simp only [patchOption, dif_neg hb0]

theorem patchOption_eq_some (h : MvPolynomial (Fin S.L) k) (hh : h ∈ C.polynomials) (b : S.DilatationPolynomialRing h) (hb : b ∈ C.localizerSets h)
    (P : S.PatchParameters) (hP : C.patchOption h hh b hb = some P) : ∃ hb0, P = C.parametersAt h hh b hb hb0 := by
  by_cases hb0 : toField (C.embed_polynomial_ne_zero h hh) b = 0
  · simp [patchOption, hb0] at hP
  · rw [C.patchOption_eq h hh b hb hb0] at hP
    exact ⟨hb0, (Option.some.inj hP).symm⟩

def patchList : List S.PatchParameters := C.polynomials.attach.toList.flatMap (fun y => C.patchListAt y.1 y.2)

theorem parametersAt_mem (h : MvPolynomial (Fin S.L) k) (hh : h ∈ C.polynomials) (b : S.DilatationPolynomialRing h) (hb : b ∈ C.localizerSets h)
    (hb0 : toField (C.embed_polynomial_ne_zero h hh) b ≠ 0) : C.parametersAt h hh b hb hb0 ∈ C.patchList := by
  unfold patchList
  rw [List.mem_flatMap]
  refine ⟨⟨h, hh⟩, by simp, ?_⟩
  unfold patchListAt
  rw [List.mem_filterMap]
  exact ⟨⟨b, hb⟩, by simp, C.patchOption_eq h hh b hb hb0⟩

theorem patchList_satisfies (P : S.PatchParameters) (hP : P ∈ C.patchList) : Hm (S.baseEmbedding P.polynomial) ∧ Hm (toField P.embed_ne_zero P.localizer) := by
  unfold patchList at hP
  rw [List.mem_flatMap] at hP
  obtain ⟨⟨h, hh⟩, -, hP⟩ := hP
  unfold patchListAt at hP
  rw [List.mem_filterMap] at hP
  obtain ⟨⟨b, hb⟩, -, hPb⟩ := hP
  obtain ⟨hb0, rfl⟩ := C.patchOption_eq_some h hh b hb P hPb
  exact ⟨C.polynomial_satisfies h hh, C.localizer_satisfies h hh b hb⟩

theorem exists_good_patchData [Desingularization.PerfectBaseField k] (T6 : S.TubeCover) (hL62 : S.SmoothChartsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree)
    (hInj : S.ToFieldInjective) (H0 : Hm 1) (hT : Hm S.tCoordinate) (hrad : S.quotientIdealA ≤ (Ideal.span (C.polynomials : Set (MvPolynomial (Fin S.L) k)) ⊔ S.quotientIdealI).radical) :
    ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ ∀ a, Hm (D.firstDenominator a) ∧ Hm (D.secondDenominator a) := by
  classical
  have hgood := good_and_fits_of_patchDataOf T6 hL62 hGA hGJ C.patchList
  refine ⟨ofPatchDataList (S.parameterPatch :: List.map patchDataOf C.patchList), hgood.1, hgood.2, ?_,
    denominators_satisfy_of_patch_list Hm H0 hT C.patchList C.patchList_satisfies⟩
  refine ⟨exists_parameter_patch_index C.patchList, C.polynomials, C.firstIdeal, C.secondIdeal, hrad, ?_⟩
  intro h hh
  refine ⟨C.polynomial_mem h hh, C.blowup_chart_characterization h hh, C.embed_polynomial_ne_zero h hh, ?_⟩
  refine le_trans (C.second_ideal_le_radical h hh) ?_
  rw [Ideal.radical_le_radical_iff, Ideal.span_le]
  intro b hb
  have hb' : b ∈ C.localizerSets h := hb
  by_cases hb0 : toField (C.embed_polynomial_ne_zero h hh) b = 0
  · have hb00 : b = 0 := hInj h (C.embed_polynomial_ne_zero h hh) (hb0.trans (map_zero _).symm)
    rw [hb00]
    exact Ideal.zero_mem _
  · obtain ⟨a, ha⟩ := exists_isPatchOf_of_mem C.patchList _ (C.parametersAt_mem h hh b hb' hb0)
    exact Ideal.le_radical (Ideal.subset_span ⟨a, C.chartMap h hh, hb0, C.exponent h hh b hb',
      C.leftIdeal h hh b hb', C.rightIdeal h hh b hb', ha⟩)

end CoveringChoice

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
