import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturatedMonoidChartOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem sncComponentOtherMonomialsUnits : SncComponentOtherMonomialsUnits.{u} p := by
  classical
  intro K _ _ _ F m D A r Q e α β hFOK hDD hOver hA T hB hU hPts R hR hRu C t ht hCe hCQ j O hO hRO i hti l hli
  by_contra hlu
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hOX : O ∈ F.X := ((hDD.1 j).2 O hO).1
  have hOdvr := ((hDD.1 j).2 O hO).2.1
  obtain ⟨⟨s, -, -, -, hXeq⟩, -⟩ := F.var
  have hXloc : ∀ S ∈ F.X, IsLocalSubalgebra S := by
    intro S hS
    rw [hXeq] at hS
    obtain ⟨A₁, -, hSA₁⟩ := Set.mem_iUnion₂.1 hS
    obtain ⟨P, hP, rfl⟩ := hSA₁
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP
  obtain ⟨x₀, hx₀, hdx₀⟩ := hOver R hR
  have hx₀' := hx₀
  rw [hXeq] at hx₀'
  obtain ⟨A₀, hA₀s, hx₀A₀⟩ := Set.mem_iUnion₂.1 hx₀'
  have hOloc := hXloc O hOX
  obtain ⟨R₀, ⟨hR₀, hdR₀⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hOloc (hdx₀.1.trans hRO)
  have hR₀X : R₀ ∈ F.X := by
    rw [hXeq]
    exact Set.mem_iUnion₂.2 ⟨A₀, hA₀s, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_trans hx₀A₀ hR₀⟩
  have hOR₀ : O = R₀ := eq_of_dominates_of_mem_space F hOloc hOX hR₀X ⟨le_rfl, Set.Subset.rfl⟩ hdR₀
  obtain ⟨R₁, ⟨hR₁, hdR₁⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hOloc hRO
  have hR₀R₁ : R₀ ≤ R₁ := by
    obtain ⟨P₀, hP₀, rfl⟩ := hR₀
    apply Algebra.adjoin_le
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact le_of_mem_spec hR₁ (hdx₀.1 hz)
    · have hbU : IsUnitIn (localizationAt x₀ P₀) (b : K) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP₀ b).2 hb
      have hbO : IsUnitIn O (b : K) := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup.isUnitIn_of_le hdR₀.1 hbU
      exact (isUnitIn_of_dominates hdR₁ (le_of_mem_spec hR₁ (hdx₀.1 b.2)) hbO).2.2
  have hOR₁ : O = R₁ := le_antisymm (by rw [hOR₀]; exact hR₀R₁) hdR₁.1
  obtain ⟨P, hP, hR₁P⟩ := hR₁
  rw [hR₁P] at hOR₁
  have hpt : IsChartPoint R := ⟨A, hA, hR⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  have hS : IsPositiveOrthant C := hCQ
  have hQA : ∀ q ∈ Q, unitMonomial e q ∈ A := fun q hq => T.emem q hq
  have hAR := le_of_mem_spec hR
  have hxN : ∀ a, unitMonomial e (t a) ∈ nonUnitsIn O → C.boundaryEquation a ∈ nonUnitsIn O := by
    intro a ha
    have e1 : C.boundaryEquation a = unitMonomial e (t a) * ((C.e a : K) / unitMonomial e (t a)) := by
      rw [LogCoordinates.boundaryEquation, mul_div_cancel₀ _ (unitMonomial_ne_zero _ _)]
    rw [e1]
    exact mul_mem_nonUnitsIn ha (hRO (hCe a).1)
  have hxi := hxN i hti
  have hxl := hxN l ⟨hRO (hAR (hQA _ (ht l))), hlu⟩
  set f := maximalIdealGenerators C (boundaryEquation_mem C hS) with hfdef
  have hprime := isPrime_span_image_comp_inl f (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim {i}
  have hnot := notMem_span_image_comp_inl f (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim (S := {i}) (i := l) (by simpa using hli)
  rw [Set.image_singleton] at hprime hnot
  set I := Ideal.span {f (Sum.inl i)} with hI
  have hfi : ((f (Sum.inl i) : R) : K) = C.boundaryEquation i := rfl
  have hfl : ((f (Sum.inl l) : R) : K) = C.boundaryEquation l := rfl
  have hinP : ∀ z : R, (z : K) ∈ nonUnitsIn O → z ∈ P := by
    intro z hz
    by_contra hzP
    rw [hOR₁] at hz
    exact hz.2 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP z).2 hzP)
  have hiP := hinP _ (hfi ▸ hxi)
  have hlP := hinP _ (hfl ▸ hxl)
  have hIP : I ≤ P := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact hiP
  have hx0 : ∀ a, C.boundaryEquation a ≠ 0 := fun a => Units.ne_zero _
  rcases hOdvr.1 (C.boundaryEquation l / C.boundaryEquation i) with h1 | h1
  · rw [hOR₁] at h1
    obtain ⟨a, b, hb, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 h1
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
    have hk : b * f (Sum.inl l) = a * f (Sum.inl i) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, hfi, hfl]
      rw [div_eq_div_iff (hx0 i) hb0] at hab
      linear_combination hab
    have hmem : b * f (Sum.inl l) ∈ I := by
      rw [hk]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rcases hprime.mem_or_mem hmem with h2 | h2
    · exact hb (hIP h2)
    · exact hnot h2
  · rw [inv_div, hOR₁] at h1
    obtain ⟨a, b, hb, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 h1
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
    have hk : a * f (Sum.inl l) = b * f (Sum.inl i) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, hfi, hfl]
      rw [div_eq_div_iff (hx0 l) hb0] at hab
      linear_combination -hab
    have hmem : a * f (Sum.inl l) ∈ I := by
      rw [hk]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rcases hprime.mem_or_mem hmem with h2 | h2
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
      have hbc : b = c * f (Sum.inl l) := by
        apply Subtype.ext
        have hk' := congrArg Subtype.val hk
        rw [← hc] at hk'
        simp only [Subalgebra.coe_mul, hfi, hfl] at hk' ⊢
        have := hx0 i
        apply mul_right_cancel₀ this
        linear_combination -hk'
      exact hb (by rw [hbc]; exact P.mul_mem_left _ hlP)
    · exact hnot h2

theorem unitPointsOfLargerMonoidChartMemSpec : UnitPointsOfLargerMonoidChartMemSpec.{u} p := unitPointsOfLargerMonoidChartMemSpec_of_snc p (sncComponentOtherMonomialsUnits p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
