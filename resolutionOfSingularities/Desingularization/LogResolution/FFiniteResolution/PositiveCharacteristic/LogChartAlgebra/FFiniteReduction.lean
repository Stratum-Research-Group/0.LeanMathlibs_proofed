import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorificMonoid
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.ReductionToFFinite
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def forgetExpChar {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogCoordinatesFFinite R πR :=
  ⟨C.r, C.c, C.d, C.e, C.Q, C.y, C.W, C.fg, C.sat, C.gen, C.maxl, C.res, C.dim.2, C.bdry⟩

def ofExpCharGtOne (hp : 1 < ringExpChar K) {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogCoordinatesFFinite R πR) : LogCoordinates R πR :=
  ⟨C.r, C.c, C.d, C.e, C.Q, C.y, C.W, C.fg, C.sat, C.gen, C.maxl, C.res, ⟨hp, C.dim⟩, C.bdry⟩

theorem one_lt_ringExpChar (k K : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] : 1 < ringExpChar K := by
  rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
  exact Desingularization.LogResolution.FFiniteCharPos.pos

theorem isLogRegular_iff_isLogRegularFFinite (hp : 1 < ringExpChar K) (π : IdealSheaf k K) (R : Subalgebra k K) : IsLogRegular π R ↔ Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.IsLogRegularFFinite π R :=
  ⟨fun ⟨C⟩ => ⟨forgetExpChar C⟩, fun ⟨C⟩ => ⟨ofExpCharGtOne hp C⟩⟩

theorem isStrictNormalCrossings_iff_isStrictNormalCrossingsFFinite (hp : 1 < ringExpChar K) (π : IdealSheaf k K) (R : Subalgebra k K) : IsSimpleNormalCrossingsAt π R ↔ Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.IsStrictNormalCrossingsFFinite π R :=
  ⟨fun ⟨C, h⟩ => ⟨forgetExpChar C, h⟩, fun ⟨C, h⟩ => ⟨ofExpCharGtOne hp C, h⟩⟩

theorem isLogChartRing_of_isLogChart {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (h : IsLogChart π A e Q y W a₀) :
    Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.IsLogChartRing π A e Q y W a₀ := by
  obtain ⟨h1, h2, h3, h4, ⟨-, h5, h5'⟩, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ⟨Algebra.adjoin_le h5, fun f hf => ?_⟩, h6.2, h7⟩
  have := h5' f hf
  rw [← Set.union_assoc, ← Set.union_assoc] at this
  exact this

theorem isLogChart_of_isLogChartRing (hp : 1 < ringExpChar K) {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (h : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.IsLogChartRing π A e Q y W a₀) : IsLogChart π A e Q y W a₀ := by
  obtain ⟨h1, h2, h3, h4, ⟨h5, h5'⟩, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ⟨hp, fun x hx => h5 (Algebra.subset_adjoin hx), fun f hf => ?_⟩, ⟨hp, h6⟩, h7⟩
  rw [← Set.union_assoc, ← Set.union_assoc]
  exact h5' hf
end

variable (k : Type u) [Field k]
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

theorem separatingBasis_of_fFinite (h : LogCoordPBasisTaylorIntegral k) : LogCoordIsPBasis k := by
  intro K _ _ π R hR C
  obtain ⟨h1, h2, -⟩ := h K π R hR (forgetExpChar C)
  refine ⟨⟨C.dim.1, ?_, fun f hf => ?_⟩, h2⟩
  · have hm : ∀ x ∈ ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y : Set K), x ∈ R := by
      intro x hx
      have : x ∈ nonUnitsIn R := by rw [C.maxl]; exact Submodule.subset_span hx
      exact this.1
    rintro x ((⟨a, ha, rfl⟩ | hx) | ⟨i, rfl⟩)
    · by_cases h0 : a = 0
      · subst h0; simp [laurentMonomial]
      · exact hm _ (Or.inl ⟨a, ha, h0, rfl⟩)
    · exact hm _ (Or.inr hx)
    · exact C.res.1 i
  · rw [← Set.union_assoc, ← Set.union_assoc]
    exact h1 hf

theorem taylorAtPoint_of_fFinite (h : TaylorMapExistsUnique k) : TaylorMapExistsUniqueAtPoint k := fun K _ _ π R hR C => h K π R hR (forgetExpChar C)

theorem logChartTaylorMapExistsUnique_of_logChartRingTaylorExistsUnique (h : LogChartRingTaylorExistsUnique k) : LogChartTaylorMapExistsUnique k :=
  fun K _ _ π A r c d e Q y W a₀ hc => h K π A r c d e Q y W a₀ (isLogChartRing_of_isLogChart hc)

theorem logChartOnBasicOpen_of_goodPointHasLogChartRing (h : GoodPointHasLogChartRing k) : LogChartOnBasicOpen k := fun K _ _ π A R hA hR hS C => by
  obtain ⟨s, hs, hu, a₀, hc⟩ := h K π A R hA hR hS (forgetExpChar C)
  exact ⟨s, hs, hu, a₀, isLogChart_of_isLogChartRing C.dim.1 hc⟩

theorem logChartPointHasLogCoord_of_logChartRingPointsGood (h : LogChartRingPointsGood k) : LogChartPointHasLogCoord k := fun K _ _ π A r c d e Q y W a₀ hc R hR => by
  obtain ⟨C, φ, h1⟩ := h K π A r c d e Q y W a₀ (isLogChartRing_of_isLogChart hc) R hR
  exact ⟨ofExpCharGtOne hc.2.2.2.2.2.1.1 C, φ, h1⟩

theorem logChartSaturatedBaseChange_of_logChartRingAdjoinSaturated (h : LogChartRingAdjoinSaturated k) : LogChartSaturatedBaseChange k := fun K _ _ π π' A r c d e Q Q' y W a₀ hc h1 h2 h3 h4 => by
  obtain ⟨hN, hc'⟩ := h K π π' A r c d e Q Q' y W a₀ (isLogChartRing_of_isLogChart hc) h1 h2 h3 h4
  exact ⟨hN, isLogChart_of_isLogChartRing hc.2.2.2.2.2.1.1 hc'⟩

theorem taylorStableIdealMonomial_of_taylorStableIdealIsMonomial (h : TaylorStableIdealIsMonomial k) : TaylorStableIdealMonomial k := fun K _ _ π R hR C => h K π R hR (forgetExpChar C)

theorem logChartFaceIsUnitFace_of_chartExistsPointOfFace (h : ChartExistsPointOfFace k) : LogChartFaceIsUnitFace k :=
  fun K _ _ π A r c d e Q F y W a₀ hc => h K π A r c d e Q F y W a₀ (isLogChartRing_of_isLogChart hc)

theorem monomialUnitExponentEqZero_of_logCoordUnitMonomialExponentZero (h : LogCoordUnitMonomialExponentZero k) : MonomialUnitExponentEqZero k := fun K _ _ π R hR C => h K π R hR (forgetExpChar C)

theorem logChartUnitExponentMemUnitFace_of_chartUnitExponentMemFaceClosure (h : ChartUnitExponentMemFaceClosure k) : LogChartUnitExponentMemUnitFace k :=
  fun K _ _ π A r c d e Q y W a₀ hc => h K π A r c d e Q y W a₀ (isLogChartRing_of_isLogChart hc)

theorem stratumCondition_of_fFinite (h : FreeCoordinatesEmptyOfMonomialRadical k) : NoFreeParamsAtMonomialPoint k := fun K _ _ π R hR C => h K π R hR (forgetExpChar C)

theorem strictNormalCrossingsRegular_of_fFinite [Desingularization.LogResolution.FFiniteCharPos k] (h : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.SncIffRegularMonomialBoundary k) : SncIffRegularMonomialBoundary k := fun K _ _ π R _ hR =>
  (isStrictNormalCrossings_iff_isStrictNormalCrossingsFFinite (one_lt_ringExpChar k K) π R).trans (h K π R hR)

theorem toricChartGood_of_fFinite [Desingularization.LogResolution.FFiniteCharPos k] (h : TorusBlowupGood k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMap k := by
  intro K K' _ _ _ _ i μ E M c g hS R' hR' hG R'' hR''
  obtain ⟨h1, h2⟩ := h i μ E M c g ⟨hS.tr, hS.top, hS.pos, hS.chart, hS.inv, hS.unit, hS.g_mem, hS.g_ne, hS.mu⟩ R' hR'
    ((isLogRegular_iff_isLogRegularFFinite (one_lt_ringExpChar k K') _ _).1 hG) R'' hR''
  exact ⟨(isLogRegular_iff_isLogRegularFFinite (one_lt_ringExpChar k K') _ _).2 h1, (isLogRegular_iff_isLogRegularFFinite (one_lt_ringExpChar k K) _ _).2 h2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.ReductionToFFinite
