import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.FractionOfChartSections
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.stalkIsFractionOfChartSections_of_chartRings (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.ExistsGoodGradedChart.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.GradedChartToroidal.{u} p) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.NormalizedBlowupStalks.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.StalkIsFractionOfChartSections.{u} p := by
  intro Tr κ δ E X hIn x
  have hNBl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.σ X.D.weightIdealProduct := hIn.2.2.1.2
  obtain ⟨U, hU, hyU, alg, hG⟩ := hC Tr κ δ E X hIn (X.σ.base x)
  obtain ⟨K', K'', i1, i2, i3, i4, i5, i6, i7, i8, ι, c, f, hinj, -, hTS, -, -⟩ :=
    hT Γ(X.D.U.Ifff.subscheme, U.1) (X.D.gY.wt U) κ.r0 _ _ hG
  let ψ : Γ(X.D.U.Ifff.subscheme, U.1) ≃+* ι.range := (AlgEquiv.ofInjective ι hinj).toRingEquiv
  have hxU : x ∈ X.σ ⁻¹ᵁ U.1 := hyU
  obtain ⟨R, -, R'', -, e, he⟩ := hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'' X.D.U.Ifff.subscheme X.FS X.D.weightIdealProduct X.σ hNBl U ι.range ψ
    hTS.chart x hxU
  have he' : ∀ a, ((e (X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hxU (X.σ.app U.1 a)) : R'') : K'') = ι a := he
  refine ⟨U, hU, hxU, fun s => ?_⟩
  obtain ⟨a0, ha0, b0, hb0, hb, hs⟩ := hTS.chart.2.1 ((e s : R'') : K'')
  obtain ⟨a, rfl⟩ := ha0
  obtain ⟨b, rfl⟩ := hb0
  have hb' : ι b ≠ 0 := hb
  have hs' : ((e s : R'') : K'') = ι a / ι b := hs
  refine ⟨a, b, fun h0 => hb' ?_, ?_⟩
  · rw [← he', h0, map_zero, ZeroMemClass.coe_zero]
  · apply e.injective
    apply Subtype.ext
    simp only [map_mul, MulMemClass.coe_mul, he', hs']
    exact div_mul_cancel₀ _ hb'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.FractionOfChartSections
