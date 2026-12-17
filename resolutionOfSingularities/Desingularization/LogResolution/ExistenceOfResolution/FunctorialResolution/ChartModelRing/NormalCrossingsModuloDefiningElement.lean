import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.RegularPartialSystems
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnsModP
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.NormalCrossingsModuloDefiningElement
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.snc_monomial_modulo_definingElement : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.SncModuloDefiningElement.{u} p := by
  intro s X χ L γ hSt Q _
  classical
  haveI := χ.et
  let y : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) := ⟨Q, inferInstance⟩
  let g := Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)
  let Sy := (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.stalk y
  haveI hloc : IsLocalization.AtPrime Sy Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isLocalization_stalk y
  have hreg0 := X.crs.2.2.2.2.1 (χ.c y)
  haveI hreg : IsRegularLocalRing Sy := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_stalk_of_etale χ.c y).1
  let eS := IsLocalization.algEquiv Q.primeCompl Sy (Localization.AtPrime Q)
  have hregL : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularLocalRing.of_ringEquiv eS.toRingEquiv
  suffices hS : ∃ (k : ℕ) (x : Fin k → Sy) (α : Fin k → ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x ∧ (∀ l, 1 ≤ α l) ∧
      Ideal.span {algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) Sy g} = Ideal.span {∏ l, x l ^ α l} by
    obtain ⟨k, x, α, hx, hα, hsp⟩ := hS
    refine ⟨hregL, k, fun l => eS (x l), α, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.isPartOfRegularSystemOfParameters_map_ringEquiv eS.toRingEquiv hx, hα, ?_⟩
    have h := congrArg (Ideal.map eS) hsp
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      AlgEquiv.commutes, map_prod] at h
    simpa only [map_pow] using h
  by_cases hgQ : g ∈ Q
  swap
  · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun l => Fin.elim0 l, linearIndependent_empty_type⟩,
      fun l => Fin.elim0 l, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, Ideal.span_singleton_one,
      Ideal.span_singleton_eq_top]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff Sy Q g).2 hgQ
  have hsupp' : ∀ y' : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}), g ∈ y'.asIdeal →
      χ.c (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y') ∈
        (X.π.support : Set X.V) := by
    intro y' hy'
    have hm : (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y') ∈
        (X.π.comap χ.c).support := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_support_spec_iff, hSt.2.2.2.2.1]
      intro r hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      exact Ideal.mul_mem_left _ _ hy'
    rw [Scheme.IdealSheafData.support_comap] at hm
    exact hm
  obtain ⟨-, k, z, hz, hdim, ⟨σ, hσ, hcol⟩, -, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNormalCrossingsAt_comap χ.c X.B X.π y (X.crs.2.2.2.2.2.2.2.2.2.2 _ (hsupp' y hgQ))
  have hzp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal z hz hdim
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.span_eq_monomial_of_regular_partial_system z hzp _ fun P hP hgP => ?_
  let y' : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) :=
    ⟨P.comap (algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) Sy), Ideal.comap_isPrime _ _⟩
  have hle : y'.asIdeal ≤ y.asIdeal := by
    have h1 : P ≤ maximalIdeal Sy := le_maximalIdeal hP.ne_top
    intro r hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Sy Q r).1 (h1 hr)
  have h : (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y') ⤳ y :=
    (PrimeSpectrum.le_iff_specializes y' y).1 hle
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ((X.crs.2.2.2.2.2.2.2.2.2.1).symm ▸ hsupp' y' hgP :
    χ.c (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y') ∈ ⋃ n, X.B n)
  have hny : χ.c y ∈ X.B n :=
    (h.map χ.c.continuous).mem_closed (X.crs.2.2.2.2.2.2.2.2.1 n) hn
  have hc := (hcol ⟨n, hny⟩ _ h).1 hn
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.not_isUnit_stalkSpecializes_iff h, IsLocalization.map_under Q.primeCompl Sy P] at hc
  exact ⟨_, hc⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.NormalCrossingsModuloDefiningElement
