import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceComplementPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FacetBoundaryComponent
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NatMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.QuotientByFaceFree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExtensionByIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem logChartComponentsAreFacets_conditions_of_isPrime (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {π' : IdealSheaf k K} {V : PointSpace k K} {R : Subalgebra k K} (hR : R ∈ spec A)
    (hspec : ∀ ξ ∈ components V π' R, ξ ∈ spec A) (hrad : ∀ R' ∈ spec A, radicalIn R' (π' R') = radicalIn R' {unitMonomial e β})
    (h1 : ∀ ξ ∈ components V π' R, ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
      (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧ ∀ a, ord π' ξ (unitMonomial e a) = φ a)
    (h2 : ∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
      ∃ ξ ∈ components V π' R, ∀ a, ord π' ξ (unitMonomial e a) = φ a)
    (hI : ∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
      (Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ}).IsPrime) :
    (∀ ξ ∈ components V π' R, ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
      (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧ ∀ a, ord π' ξ (unitMonomial e a) = φ a) ∧
    (∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
      ∃ ξ ∈ components V π' R, ∀ a, ord π' ξ (unitMonomial e a) = φ a) ∧
    (∀ ξ₁ ∈ components V π' R, ∀ ξ₂ ∈ components V π' R,
      (∀ a, ord π' ξ₁ (unitMonomial e a) = ord π' ξ₂ (unitMonomial e a)) → ξ₁ = ξ₂) ∧
    ∀ a, (∀ ξ ∈ components V π' R, 0 ≤ ord π' ξ (unitMonomial e a)) → ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, IsUnitIn R (unitMonomial e a₂) ∧ a = a₁ - a₂ := by
  refine ⟨h1, h2, fun ξ₁ hξ₁ ξ₂ hξ₂ heq => ?_, fun a ha => exists_eq_sub_of_ord_nonneg T hR h2 a ha⟩
  obtain ⟨φ, hφ, hφR, hord₁⟩ := h1 ξ₁ hξ₁
  have hord₂ : ∀ a, ord π' ξ₂ (unitMonomial e a) = φ a := fun a => (heq a).symm.trans (hord₁ a)
  have h₁A := hspec ξ₁ hξ₁
  have h₂A := hspec ξ₂ hξ₂
  exact eq_of_ord_eq_isFacetFunctional T hR h₁A h₂A (hrad ξ₁ h₁A) (hrad ξ₂ h₂A) hξ₁.2.1 hξ₂.2.1 hξ₁.2.2 hξ₂.2.2 hφ hord₁ hord₂
    (hI φ hφ hφR)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

set_option maxHeartbeats 800000 in
theorem logChartComponentsAreFacets_divisorChartStructure : LogChartComponentsAreFacets (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (DivisorChartStructure.divisorChartStructure p) := by
  intro K _ _ _ πb V A r c d e Q y W a₀ hV hL hAV R hR
  obtain ⟨hA, -, -, hgen, ⟨Fr, m, D, α, -, -, -, hπ, ⟨T⟩, hBd, hUD, hPU⟩, -, -, -, -⟩ := hL
  subst hπ
  have hBa := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hVa := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p
  have hSR := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.isRegularLocalRingOfSnc p
  have hM := chartMonomialExpansionProperties_powerSeriesBaseRing p
  have hpn := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure.not_isUnit_natCast_residueChar p
  have hp : Nat.Prime p.p := Fact.out
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hspec : ∀ ξ ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback Fr.X Fr.π) D) R, ξ ∈ spec A := fun ξ hξ =>
    ToricLogChart.BoundaryOrder.mem_spec_of_le_of_mem hBa hVa hV hR (hAV hR) hξ.1 hξ.2.1
  have hrad : ∀ R' ∈ spec A, radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback Fr.X Fr.π) D R') = radicalIn R' {unitMonomial e a₀} :=
    fun R' h => (hBd R' h).2
  by_cases hα : IsUnitIn R (unitMonomial e α)
  · obtain ⟨C, hCQ, t, φs, ht, hφs, hφsU, hδ, hdec, hCt, -, -⟩ := hPU R hR hα
    have hpt : IsChartPoint R := ⟨A, hA, hR⟩
    have hQR : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hR ha
    have hfe : ∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ →
        (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) → ∃ i, φ = φs i := fun φ hφ hφR =>
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets.exists_eq_dual_of_isFacetFunctional_of_free Q hgen {a | IsUnitIn R (unitMonomial e a)} t φs ht hφs (fun i q hq hu => hφsU i q hq hu) hδ
        hdec hφ hφR
    have hpr : ∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ →
        (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
        (Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ}).IsPrime ∧
        ∀ a ∈ Q, ∀ x : R, (x : K) = unitMonomial e a → x ∈ Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ} → φ a ≠ 0 := by
      intro φ hφ hφR
      obtain ⟨i, rfl⟩ := hfe φ hφ hφR
      exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets.isPrime_span_faceComplementMonomials hpt C hCQ t φs hQR ht hCt hδ hφsU hdec i
    have hFC := fun (φ : (Fin r → ℤ) →+ ℤ) (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
        (hφR : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) (hφα : φ α = 0) =>
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets.exists_isBoundaryComponent_of_isFacetFunctional hSR T hV hAV hBd hUD hR hφ hφR hφα (hpr φ hφ hφR).1 (hpr φ hφ hφR).2
    refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets.logChartComponentsAreFacets_conditions_of_isPrime T hR hspec hrad (fun ξ hξ => ?_) (fun φ hφ hφR => ?_) (fun φ hφ hφR => (hpr φ hφ hφR).1)
    · have hξA := hspec ξ hξ
      have hu : IsUnitIn ξ (unitMonomial e α) := ⟨hξ.2.1 hα.1, hα.2.1, hξ.2.1 hα.2.2⟩
      have h1 : (1 : K) ∈ pullback Fr.X Fr.π ξ := by
        rw [(hBd ξ hξA).1]
        exact mem_spanIn_singleton_iff.2 ⟨(unitMonomial e α)⁻¹, hu.2.2, by rw [inv_mul_cancel₀ hu.2.1]⟩
      obtain ⟨φ, h1', h2', h3', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets.exists_isFacetFunctional_of_mem_components hBa hVa hSR T hV hAV hBd hUD hR hFC ξ hξ h1
      exact ⟨φ, h1', h2', h3'⟩
    · obtain ⟨P, ξ, hP, rfl, -, hRξ, hc, hord, -⟩ := hFC φ hφ hφR (hφR α T.αmem hα)
      exact ⟨_, ⟨hAV ⟨P, hP, rfl⟩, hRξ, hc⟩, hord⟩
  · have hαR : unitMonomial e α ∈ nonUnitsIn R := ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hR T.αmem, hα⟩
    have hFC := fun (φ : (Fin r → ℤ) →+ ℤ) (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
        (hφR : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) (hφα : φ α = 0) =>
      exists_localizationAt_boundaryComponent_of_facet_eq_zero hM hSR hp hpn T hV hAV hBd hUD hR hαR hφ hφR hφα
    refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets.logChartComponentsAreFacets_conditions_of_isPrime T hR hspec hrad (fun ξ hξ => ?_) (fun φ hφ hφR => ?_) (fun φ hφ hφR =>
      isPrime_span_unitMonomial_not_mem_face hM hp hpn T hR hαR (faceOfFunctional Q φ) (mem_faceOfFunctional_of_add_mem hφ.1) (fun a ha hu => ⟨ha, hφR a ha hu⟩))
    · have hξA := hspec ξ hξ
      by_cases h1 : (1 : K) ∈ pullback Fr.X Fr.π ξ
      · obtain ⟨φ, h1', h2', h3', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets.exists_isFacetFunctional_of_mem_components hBa hVa hSR T hV hAV hBd hUD hR hFC ξ hξ h1
        exact ⟨φ, h1', h2', h3'⟩
      · have hαξ : unitMonomial e α ∈ nonUnitsIn ξ := by
          refine ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hξA T.αmem, fun hu => h1 ?_⟩
          rw [(hBd ξ hξA).1]
          exact mem_spanIn_singleton_iff.2 ⟨(unitMonomial e α)⁻¹, hu.2.2, by rw [inv_mul_cancel₀ hu.2.1]⟩
        obtain ⟨φ, h1', h2', h3', -⟩ := exists_isFacetFunctional_ord_of_isBoundaryComponent hM hp hpn T hξA hαξ (hrad ξ hξA) hξ.2.1 hξ.2.2
        exact ⟨φ, h1', h2', h3'⟩
    · by_cases hφα : φ α = 0
      · obtain ⟨P, ξ, hP, rfl, -, hRξ, hc, hord, -⟩ := hFC φ hφ hφR hφα
        exact ⟨_, ⟨hAV ⟨P, hP, rfl⟩, hRξ, hc⟩, hord⟩
      · obtain ⟨ξ, hξA, hRξ, hc, hord⟩ :=
          exists_boundaryComponent_ord_eq_of_facet_ne_zero hM (dvrPointIsLogRegular _) hp hpn T hV hAV hrad hR hαR hφ hφR hφα
        exact ⟨ξ, ⟨hAV hξA, hRξ, hc⟩, hord⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
