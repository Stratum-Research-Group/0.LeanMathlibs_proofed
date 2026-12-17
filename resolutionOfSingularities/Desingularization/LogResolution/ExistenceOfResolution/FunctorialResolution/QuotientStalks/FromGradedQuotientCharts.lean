import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterGerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterNonvanishing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.DomainStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.InjectivityOffUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.StalkMapRange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.FromGradedQuotientCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.descentExponent_pos {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) : 1 ≤ κ.r0 := by
  obtain ⟨-, -, ⟨hD, -⟩, -⟩ := hX
  exact hD.2.2.1 ▸ X.D.Er.r0_pos

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.quotientSurjective_of_gradedQuotientCharts (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.GradedQuotientChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.SurjectiveOntoNonUnitLocus.{u} p := by
  intro Tr κ δ E X hX qb hqb z _
  obtain ⟨V, hzV, hU, 𝒜, hI, hM, -, hinj, h0, -⟩ := hC Tr κ δ E X hX qb hqb z
  let _ : GradedRing 𝒜 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal 𝒜 hI hM
  obtain ⟨y, -, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.exists_preimage_of_degree_zero_range qb V.2 hU 𝒜 hinj h0 z hzV
  exact ⟨y, hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.quotientRange_of_gradedQuotientCharts (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.GradedQuotientChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkRangeWeightZero.{u} p := by
  intro Tr κ δ E X hX qb hqb x _
  obtain ⟨V, hzV, hU, 𝒜, hI, hM, ⟨w, hwd, hwu⟩, -, h0, hW0⟩ := hC Tr κ δ E X hX qb hqb (qb.base x)
  let _ : GradedRing 𝒜 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal 𝒜 hI hM
  have hxU : x ∈ qb ⁻¹ᵁ V.1 := hzV
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isDomain_stalk_source hX x
  rw [hW0 x hxU]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.range_stalkMap_eq_homogeneous_fractions qb V.2 hU 𝒜 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.descentExponent_pos hX) hwd hwu h0 x hxU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.quotientStalks_of_gradedQuotientCharts (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.GradedQuotientChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientStalkMap.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.quotientStalk_of_surjective_range p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.quotientSurjective_of_gradedQuotientCharts p hC) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.quotientRange_of_gradedQuotientCharts p hC)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.FromGradedQuotientCharts
