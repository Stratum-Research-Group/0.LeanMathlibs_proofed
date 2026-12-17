import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.ChartEquations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.mem_zeroLocus_spec_iff {R : Type u} [CommRing R] (r : R) (y : Spec (CommRingCat.of R)) :
    y ∈ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv r} ↔
      r ∈ y.asIdeal := by
  rw [Scheme.zeroLocus_singleton]
  have h2 := basicOpen_eq_of_affine (R := CommRingCat.of R) r
  have key : (y ∉ PrimeSpectrum.basicOpen r) ↔ r ∈ y.asIdeal := not_not
  rw [← key, Set.mem_compl_iff]
  exact (SetLike.ext_iff.mp h2 y).not

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.monomial_eq_map_monomial {V : Scheme.{u}} (χ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (φ : χ.S →+* χ'.S) (e : Fin χ.n ≃ Fin χ'.n)
    (ht : ∀ i, χ'.C.coord (e i) = φ (χ.C.coord i)) (hα : ∀ i, χ'.C.α (e i) = χ.C.α i) :
    (∏ i, χ'.C.coord i ^ χ'.C.α i) = φ (∏ i, χ.C.coord i ^ χ.C.α i) := by
  rw [map_prod, ← Equiv.prod_comp e]
  simp only [ht, hα, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.chartEquation_eq_map {V : Scheme.{u}} (χ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (φ : χ.S →+* χ'.S) (e : Fin χ.n ≃ Fin χ'.n)
    (ht : ∀ i, χ'.C.coord (e i) = φ (χ.C.coord i)) (hα : ∀ i, χ'.C.α (e i) = χ.C.α i) (hg : χ'.C.g = φ χ.C.g) :
    χ'.C.equation p = φ (χ.C.equation p) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.monomial_eq_map_monomial χ χ' φ e ht hα, hg, map_sub, map_mul, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.mem_coordinateZeroLocus_iff {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (l : Fin χ.n) (u : χ.Domain) :
    u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord l) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u).asIdeal :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.mem_zeroLocus_spec_iff _ u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_basic_open_colors_eq {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsNoetherianRing (χ.S ⧸ Ideal.span {χ.C.equation p})]
    (w : χ.Domain) (A : Set V) (hA : IsClosed A) (Ln : Finset (Fin χ.n))
    (hw : ∀ w' : χ.Domain, w' ⤳ w → (χ.c.base w' ∈ A ↔ ∃ l ∈ Ln, w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l)) :
    ∃ h, h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal ∧
      ∀ u : χ.Domain, h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u).asIdeal → (χ.c.base u ∈ A ↔ ∃ l ∈ Ln, u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l) := by
  have hcl : IsClosed ((χ.c.base ⁻¹' A : Set χ.Domain) : Set (PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}))) :=
    hA.preimage χ.c.continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hcl
  have hmem : ∀ u : χ.Domain, (χ.c.base u ∈ A ↔ I ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u).asIdeal) := by
    intro u
    have : (χ.c.base u ∈ A) ↔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u) ∈ PrimeSpectrum.zeroLocus (I : Set (χ.S ⧸ Ideal.span {χ.C.equation p})) := by
      rw [← hI]; rfl
    rw [this, PrimeSpectrum.mem_zeroLocus]
    rfl
  have hz : ∀ u : χ.Domain, (∃ l ∈ Ln, u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l) ↔ (∏ l ∈ Ln, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord l)) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u).asIdeal := by
    intro u
    rw [Ideal.IsPrime.prod_mem_iff]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.mem_coordinateZeroLocus_iff]
  obtain ⟨h, hP, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_spread_prime_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal I (∏ l ∈ Ln, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord l)) (by
    intro q hq hqP
    let u : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) := ⟨q, hq⟩
    have hsp : u ⤳ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w := (PrimeSpectrum.le_iff_specializes u (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w)).1 hqP
    have := hw u hsp
    exact (hmem u).symm.trans (this.trans (hz u)))
  exact ⟨h, hP, fun u hu => (hmem u).trans ((H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u).asIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u).isPrime hu).trans (hz u).symm)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.ChartEquations
