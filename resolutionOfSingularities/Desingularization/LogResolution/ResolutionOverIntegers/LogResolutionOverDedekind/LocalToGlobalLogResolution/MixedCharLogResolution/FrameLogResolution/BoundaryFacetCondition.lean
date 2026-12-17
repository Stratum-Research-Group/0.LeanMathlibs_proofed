import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DVRSubalgebraValuation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ProductOrthantFacets Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HeightTwoValuation

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem nonunitMonomialsProportionalAtDVR : NonunitMonomialsProportionalAtDVR.{u} p := by
  classical
  intro K _ _ _ A r Q e α β T R hRs hαR O hOs hO hRO _ q₁ hq₁ q₂ hq₂ hn₁ hn₂
  have hp : Nat.Prime p.p := Fact.out
  have hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := MonomialIntegralClosure.not_isUnit_natCast_residueChar p
  obtain ⟨hexp, -, -, -, hd, he, hf⟩ := chartMonomialExpansionProperties_powerSeriesBaseRing.{u} p K A p Q e α β hp hpu T R hRs hαR
  have hAR := le_of_mem_spec hRs
  obtain ⟨a, c, ha, hc, hu⟩ := exists_pow_div_pow_isUnitIn hO hn₁ hn₂ (Units.ne_zero _) (Units.ne_zero _)
  obtain ⟨P, hP, rfl⟩ := hOs
  obtain ⟨a', s, hsP, hus⟩ := (SplitToricChart.mem_localizationAt_iff hP).1 hu.1
  have hsO : IsUnitIn (localizationAt A P) (s : K) := SplitToricChart.isUnitIn_localizationAt_of_not_mem hsP
  have hs0 : (s : K) ≠ 0 := hsO.2.1
  have hcross : unitMonomial e q₁ ^ a * s = (a' : K) * unitMonomial e q₂ ^ c :=
    (div_eq_div_iff (pow_ne_zero _ (Units.ne_zero _)) hs0).1 hus
  set E : Set (Fin r → ℤ) := {x | x ∈ Q ∧ ∃ g ∈ Q, x = c • q₂ + g} with hEdef
  have hE : IsMonoidIdeal Q E := ⟨fun x hx => hx.1, fun x ⟨hx, g, hg, hxg⟩ b hb =>
    ⟨Q.add_mem hx hb, g + b, Q.add_mem hg hb, by rw [hxg]; abel⟩⟩
  set E' : Set (Fin r → ℤ) := {b | b ∈ Q ∧ a • q₁ + b ∈ E} with hE'def
  have hE' : IsMonoidIdeal Q E' := ⟨fun x hx => hx.1, fun x hx b hb =>
    ⟨Q.add_mem hx.1 hb, by rw [← add_assoc]; exact hE.2 _ hx.2 b hb⟩⟩
  have haq : a • q₁ ∈ Q := Q.nsmul_mem hq₁ a
  have hmemE : unitMonomial e (a • q₁) * s ∈ monomialSpanOfSet R e E := by
    rw [unitMonomial_nsmul, hcross]
    have hgen : unitMonomial e q₂ ^ c ∈ {f | ∃ q ∈ E, f = unitMonomial e q} :=
      ⟨c • q₂, ⟨Q.nsmul_mem hq₂ c, 0, Q.zero_mem, by rw [add_zero]⟩, by rw [unitMonomial_nsmul]⟩
    have := Submodule.smul_mem (Submodule.span R {f | ∃ q ∈ E, f = unitMonomial e q}) (⟨(a' : K), hAR a'.2⟩ : R)
      (Submodule.subset_span hgen)
    exact this
  have hsE' : (s : K) ∈ monomialSpanOfSet R e E' := by
    have hcol := (he E E hE hE).2 (a • q₁) haq
    have hin : (s : K) ∈ {f | f ∈ R ∧ unitMonomial e (a • q₁) * f ∈ monomialSpanOfSet R e E} := ⟨hAR s.2, hmemE⟩
    rw [hcol] at hin
    exact hin
  obtain ⟨S, h, hEx, hsum⟩ := hexp s (hAR s.2) hs0
  rw [hsum] at hsE'
  have hterms := (hf E' hE' S h hEx).1 hsE'
  obtain ⟨t, htS, htU⟩ : ∃ t ∈ S, IsUnitIn (localizationAt A P) (unitMonomial e t) := by
    by_contra hno
    push Not at hno
    have hall : ∀ t ∈ S, unitMonomial e t * h t ∈ nonUnitsIn (localizationAt A P) := fun t ht => by
      rw [mul_comm]
      exact mul_mem_nonUnitsIn (hRO (hEx.2.2 t ht).1) ⟨hRO (hAR (unitMonomial_mem_of_toricAdicChart T (hEx.1 ht))), hno t ht⟩
    have hsN := sum_mem_nonUnitsIn hO.1 S _ hall
    rw [← hsum] at hsN
    exact hsN.2 hsO
  have htQ : t ∈ Q := hEx.1 htS
  obtain ⟨b, hb, hbU, htb⟩ := (hd E' hE' t htQ).1 (hterms t htS)
  obtain ⟨-, -, g, hg, hgeq⟩ := htb
  have hfU : IsUnitIn (localizationAt A P) (unitMonomial e (t + b)) := by
    rw [unitMonomial_add]; exact isUnitIn_mul htU (isUnitIn_of_le hRO hbU)
  refine ⟨a, c, ha, hc, t + b, Q.add_mem htQ hb, g, hg, hfU, ?_, hgeq⟩
  have key : unitMonomial e (a • q₁) * unitMonomial e (t + b) = unitMonomial e (c • q₂) * unitMonomial e g := by
    rw [← unitMonomial_add, ← unitMonomial_add, hgeq]
  rw [unitMonomial_nsmul, unitMonomial_nsmul] at key
  have hg' : unitMonomial e g = unitMonomial e q₁ ^ a / unitMonomial e q₂ ^ c * unitMonomial e (t + b) := by
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero c (show unitMonomial e q₂ ≠ 0 from Units.ne_zero _))]
    linear_combination -key
  rw [hg']
  exact isUnitIn_mul hu hfU

theorem chartRestrictsToSubBoundaryOfCentredNonunit : ChartRestrictsToSubBoundaryOfCentredNonunit.{u} p := chartRestrictsToSubBoundaryOfCentredNonunit_of_proportionalAtDVR p (nonunitMonomialsProportionalAtDVR p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
