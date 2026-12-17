import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorChartStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartPointsOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExtensionByIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_surjective_hom_of_unitMonomial_associated {R : Subalgebra k K} {πR : Set K} (C₁ : LogCoordinates R πR) {r : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hkey : ∀ a ∈ Q, ∃ b ∈ C₁.Q, ∃ u, IsUnitIn R u ∧ unitMonomial e a = u * unitMonomial C₁.e b)
    (hC₁ : ∀ c ∈ C₁.Q, ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ unitMonomial C₁.e c = u * unitMonomial e q) :
    ∃ φ : (Fin r → ℤ) →+ (Fin C₁.r → ℤ), Function.Surjective φ ∧ C₁.Q = Q.map φ ∧
      (∀ a ∈ Q, φ a = 0 ↔ IsUnitIn R (laurentMonomial e a)) ∧ ∀ a, IsUnitIn R (laurentMonomial e a / laurentMonomial C₁.e (φ a)) := by
  choose bq hbq uq huq heq using hkey
  have hδ : ∀ i : Fin r, ∃ v : Fin C₁.r → ℤ, IsUnitIn R ((e i : K) / unitMonomial C₁.e v) := by
    intro i
    obtain ⟨q₁, h₁, q₂, h₂, hq⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.exists_eq_sub_of_closure_eq_top hgen (Pi.single i 1)
    refine ⟨bq q₁ h₁ - bq q₂ h₂, ?_⟩
    have e1 : (e i : K) / unitMonomial C₁.e (bq q₁ h₁ - bq q₂ h₂) = uq q₁ h₁ / uq q₂ h₂ := by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_single e i, hq, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sub,
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sub, heq q₁ h₁, heq q₂ h₂]
      have := (huq q₂ h₂).2.1
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero C₁.e (bq q₁ h₁)
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero C₁.e (bq q₂ h₂)
      field_simp
    rw [e1]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div (huq q₁ h₁) (huq q₂ h₂)
  choose v hv using hδ
  let φ : (Fin r → ℤ) →+ (Fin C₁.r → ℤ) :=
    { toFun := fun x => ∑ i, x i • v i
      map_zero' := by simp
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib] }
  have hφ : ∀ x, φ x = ∑ i, x i • v i := fun x => rfl
  have hratio : ∀ x, IsUnitIn R (unitMonomial e x / unitMonomial C₁.e (φ x)) := by
    intro x
    have e1 : unitMonomial e x / unitMonomial C₁.e (φ x) = ∏ i, ((e i : K) / unitMonomial C₁.e (v i)) ^ (x i) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_eq_prod e x, hφ, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sum, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_zsmul, div_zpow]
    rw [e1]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_prod _ _ fun i _ => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_zpow (hv i) _
  have hlat : ∀ c (q : Fin r → ℤ) (u : K), IsUnitIn R u → unitMonomial C₁.e c = u * unitMonomial e q → c = φ q := by
    intro c q u hu hc
    refine sub_eq_zero.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.eq_zero_of_isUnitIn_unitMonomial C₁ _ ?_)
    have e1 : unitMonomial C₁.e (c - φ q) = u * (unitMonomial e q / unitMonomial C₁.e (φ q)) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sub, hc, mul_div_assoc]
    rw [e1]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.isUnitIn_mul hu (hratio q)
  have hφQ : ∀ a (ha : a ∈ Q), φ a = bq a ha := by
    intro a ha
    refine (hlat (bq a ha) a (uq a ha)⁻¹ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_inv (huq a ha)) ?_).symm
    rw [heq a ha, ← mul_assoc, inv_mul_cancel₀ (huq a ha).2.1, one_mul]
  have hQeq : C₁.Q = Q.map φ := by
    ext c; constructor
    · intro hc
      obtain ⟨q, hq, u, hu, hcu⟩ := hC₁ c hc
      exact ⟨q, hq, (hlat c q u hu hcu).symm⟩
    · rintro ⟨a, ha, rfl⟩
      show φ a ∈ C₁.Q
      rw [hφQ a ha]; exact hbq a ha
  refine ⟨φ, fun c => ?_, hQeq, fun a ha => ?_, hratio⟩
  · obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.exists_eq_sub_of_closure_eq_top C₁.gen c
    rw [hQeq] at hc₁ hc₂
    obtain ⟨q₁, -, rfl⟩ := hc₁
    obtain ⟨q₂, -, rfl⟩ := hc₂
    exact ⟨q₁ - q₂, map_sub φ q₁ q₂⟩
  · constructor
    · intro h0
      have h0' : φ a = 0 := h0
      have := hratio a
      rw [h0', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_zero, div_one] at this
      exact this
    · intro hU
      have hU' : IsUnitIn R (unitMonomial e a) := hU
      have e1 : unitMonomial C₁.e (φ a) = unitMonomial e a / (unitMonomial e a / unitMonomial C₁.e (φ a)) := by
        have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e a
        have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero C₁.e (φ a)
        field_simp
      have hh : IsUnitIn R (unitMonomial C₁.e (φ a)) := by
        rw [e1]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div hU' (hratio a)
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.eq_zero_of_isUnitIn_unitMonomial C₁ _ hh

theorem isUnitIn_unitMonomial_div_sum_nsmul {R : Subalgebra k K} {r n : ℕ} (e : Fin r → Kˣ) (E : Fin n → Kˣ) (t : Fin n → Fin r → ℤ)
    (h : ∀ i, IsUnitIn R ((E i : K) / unitMonomial e (t i))) (c : Fin n → ℕ) :
    IsUnitIn R (unitMonomial E (fun i => (c i : ℤ)) / unitMonomial e (∑ i, c i • t i)) := by
  have e1 : unitMonomial E (fun i => (c i : ℤ)) / unitMonomial e (∑ i, c i • t i) =
      ∏ i, ((E i : K) / unitMonomial e (t i)) ^ ((c i : ℤ)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_eq_prod E, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← natCast_zsmul, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_zsmul, div_zpow]
  rw [e1]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_prod _ _ fun i _ => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_zpow (h i) _
end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsLogCoordOfLogChart_divisorChartStructure : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (divisorChartStructure p) := by
  intro K _ _ _ π A r c d e Q y W a₀ hL R hR _
  obtain ⟨-, -, -, hgen, ⟨F, m, D, α, -, -, -, hπ, ⟨T⟩, hB, -, hPU⟩, hmemA, -, hord, hrad⟩ := hL
  subst hπ
  by_cases hα : IsUnitIn R (unitMonomial e α)
  · obtain ⟨C, hCQ, t, φ, ht, -, -, -, hdec, hCt, -, -⟩ := hPU R hR hα
    refine ⟨C, exists_surjective_hom_of_unitMonomial_associated C e Q hgen ?_ ?_⟩
    · intro a ha
      obtain ⟨c, f₁, f₂, -, -, hf₁, hf₂, hsum⟩ := hdec a ha
      have hr := isUnitIn_unitMonomial_div_sum_nsmul e C.e t hCt c
      have ha' : a = f₁ + ∑ i, c i • t i - f₂ := by rw [← hsum]; abel
      refine ⟨fun i => (c i : ℤ), (hCQ _).2 fun i => Int.natCast_nonneg _,
        unitMonomial e f₁ / unitMonomial e f₂ / (unitMonomial C.e (fun i => (c i : ℤ)) / unitMonomial e (∑ i, c i • t i)),
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div hf₁ hf₂) hr, ?_⟩
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero C.e (fun i => (c i : ℤ))
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e (∑ i, c i • t i)
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e f₂
      rw [ha', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sub, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_add]; field_simp
    · intro c hc
      have hc0 := (hCQ c).1 hc
      have hcc : c = fun i => ((c i).toNat : ℤ) := funext fun i => (Int.toNat_of_nonneg (hc0 i)).symm
      refine ⟨∑ i, (c i).toNat • t i, AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (ht i) _, _,
        isUnitIn_unitMonomial_div_sum_nsmul e C.e t hCt (fun i => (c i).toNat), ?_⟩
      rw [← hcc, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero _ _)]
  · have hAR : A ≤ R := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hR).2.1
    have hmem : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => hAR (hmemA a ha)
    have hnon : unitMonomial e α ∈ nonUnitsIn R := ⟨hmem α T.αmem, hα⟩
    obtain ⟨-, ⟨C, hC⟩, -⟩ := chartPointGoodAndSncIffFree_powerSeriesBaseRing p (chartMonomialExpansionProperties_powerSeriesBaseRing p) K (pullback F.X F.π) D A p Q e α a₀ Fact.out
      (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure.not_isUnit_natCast_residueChar p) T hB R hR hnon
    refine ⟨C, exists_surjective_hom_of_unitMonomial_associated C e Q hgen
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.exists_unitMonomial_eq_isUnitIn_mul_of_radicalIn_subset C e Q a₀ hmem hord fun x hx => ?_) hC⟩
    have h2 : x ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R) :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics.mem_radicalIn_self (boundaryIdealWithDivisors_subset p F D R hx) hx
    rw [hrad R hR] at h2
    exact h2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
