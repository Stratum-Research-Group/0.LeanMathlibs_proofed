import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartFaces
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isValuedMonoid_polytopeMonoid (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) : IsValuedMonoid L.valuation (polytopeMonoid L t) where
  mul q hq q' hq' := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hq hq'
  int c hc := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid (vk := g.vE) hc

theorem chartHypotheses_of_isLogChartWith (L : FunctionFieldFormOver g B K) {A' : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ}
    {z : Fin s → L.FormField} (h : IsLogChartWith L A' t e z) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ spec A') :
    ChartHypotheses L.valuation (polytopeMonoid L.toDiscreteSubfieldOver t) e z S := by
  obtain ⟨hch, -, ⟨hle, hEt⟩, hli⟩ := h
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := DiscreteBaseLocalization.specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hAS : A' ≤ S := (hB.spec_iff.1 hS).2.1
  exact ⟨isValuedMonoid_polytopeMonoid L.toDiscreteSubfieldOver t, hli, hle.trans hAS, flatEquational_of_isEtaleInclusion hle hEt hS (hle.trans hAS), hB.nonU_add (hB.spec_iff.1 hS).1,
    (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver).isNoetherianRing_of_isPoint S ⟨A', hch, hS⟩⟩

theorem facePrimesArePrime_of_isLogChartWith (hP : LogChartFaceIdealPrime.{u}) (L : FunctionFieldFormOver g B K) {A' : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ}
    {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField} (h : IsLogChartWith L A' t e z) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ spec A') :
    FacePrimesArePrime (polytopeMonoid L.toDiscreteSubfieldOver t) e S :=
  fun F' hF hU => hP kk g B K L A' r s m t e z h S hS F' hF hU
end

theorem logChartMonomialContraction_of_logChartFaceIdealPrime (hP : LogChartFaceIdealPrime.{u}) : LogChartMonomialContraction.{u} := by
  intro kk _ g B K _ _ L A' r s m t e z h S hS S' hS' hSS' 𝔞 h𝔞 hid
  have C := chartHypotheses_of_isLogChartWith L h hS
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := DiscreteBaseLocalization.specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hAS : A' ≤ S := (hB.spec_iff.1 hS).2.1
  obtain ⟨hloc', hLoc⟩ := hB.spec_iff.1 (hB.mid hS' hAS hSS')
  exact inter_termIdealSpan_eq C (facePrimesArePrime_of_isLogChartWith hP L h hS) hSS' (hB.nonU_add hloc') (fun hx => (hB.span_loc hLoc).1 hx) ⟨h𝔞, hid⟩

end Desingularization.SemistableReduction.LevelIdeals
