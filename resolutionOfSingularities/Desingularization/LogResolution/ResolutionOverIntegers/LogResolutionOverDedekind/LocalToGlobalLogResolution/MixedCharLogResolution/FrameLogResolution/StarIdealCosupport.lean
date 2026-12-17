import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarSubdivisionCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u

section
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def StarIdealIsCosupportedInBoundary : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → ∀ η ∈ V, (1 : K) ∉ pullback F.X F.π η → IsStratum (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η →
    ∀ w : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η → ℚ, (∀ ξ, 0 < w ξ) → ∀ N : ℕ, IsCosupportedIn V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N) (pullback F.X F.π)

theorem ordIsMonoidValuation_powerSeriesBaseRing (hL : ChartToricBoundaryLocalProperties.{u} p) : OrdIsMonoidValuation (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := hL.ordF

theorem boundaryIdealWithDivisors_subset {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R := by
  apply spanIn_subset_self
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (pullback_subset F.var F.idl R ha) hb.1

theorem mem_boundaryMonoid_of_pullback_eq_spanIn {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    {g : K} (hpr : pullback F.X F.π R = spanIn R {g}) (hg : g ∈ R) (hg0 : g ≠ 0) : g ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
  refine ⟨hg, hg0, fun f hf => ⟨boundaryIdealWithDivisors_subset p F D R hf, 1, ?_⟩⟩
  rw [pow_one]
  have hsub : {f | ∃ a ∈ pullback F.X F.π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} ⊆ spanIn R {g} := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    rw [hpr] at ha
    have : a * b = (⟨b, hb.1⟩ : R) • a := by rw [Subalgebra.smul_def]; exact mul_comm a b
    rw [this]
    exact Submodule.smul_mem _ _ ha
  exact (Submodule.span_le.mpr hsub) hf

theorem starIdealIsCosupportedInBoundary_powerSeriesBaseRing (hL : ChartToricBoundaryLocalProperties.{u} p) : StarIdealIsCosupportedInBoundary.{u} p := by
  intro K _ _ _ F nD D V hGS η hηV h1η hηS w hw N R hR f hf
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hLo := ordIsMonoidValuation_powerSeriesBaseRing p hL
  have hVv : IsNormalVariety V := hGS.2.2.1
  have hpidl : IsCoherentIdeal V (pullback F.X F.π) := (hI.pull_idl F.var (isOpenSubspace_self hVv) hGS.2.2.2.1 F.idl).1
  have hfR : f ∈ R := pullback_subset F.var F.idl R hf
  by_cases hRη : R ≤ η
  swap
  · refine ⟨hfR, 1, ?_⟩
    rw [pow_one, starIdeal_of_not_le (boundaryIdealWithDivisors_subset p F D R) hRη]
    exact Submodule.subset_span hfR
  obtain ⟨g, hg⟩ := (hGS.2.2.2.2 R hR).2.2
  have hgR : g ∈ R := pullback_subset F.var F.idl R (by rw [hg]; exact Submodule.subset_span rfl)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨A, hA, hRA, hAV⟩ := (isOpenSubspace_self hVv).2 R hR
    obtain ⟨S, -, -, ⟨f₀, hf₀S, hf₀⟩, hS⟩ := hpidl A hA hAV
    have : f₀ ∈ pullback F.X F.π R := by rw [hS R hRA]; exact Submodule.subset_span hf₀S
    rw [hg] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact hf₀ (by rw [← hc, smul_zero])
  have hgen : ∀ R' ∈ V, R ≤ R' → pullback F.X F.π R' = spanIn R' {g} := by
    intro R' hR' hle
    rw [hI.gen hVv hpidl hR hR' hle, hg]
    exact spanIn_spanIn_of_le hle {g}
  have hmono : ∀ R' ∈ V, R ≤ R' → g ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R' := fun R' hR' hle =>
    mem_boundaryMonoid_of_pullback_eq_spanIn p F D (hgen R' hR' hle) (hle hgR) hg0
  have hfin := hL.fin K F D V hGS η hηV
  have hnn : ∀ ξ : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η, 0 ≤ ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 g := fun ξ =>
    ord_nonneg hLo (isChartPoint_of_mem hVv ξ.2.1) ξ.2.2.2 (hmono ξ.1 ξ.2.1 (hRη.trans ξ.2.2.1))
  have hpos : ∃ ξ : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η, 0 < ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 g := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ ξ ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η, ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ g = 0 := fun ξ hξ =>
      le_antisymm (hcon ⟨ξ, hξ⟩) (hnn ⟨ξ, hξ⟩)
    obtain ⟨η', hη'V, hηη', hη'S, hu, hiff⟩ := hL.face K F D V hGS η hηV g (hmono η hηV hRη)
    have hceq : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η = components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η' := by
      ext ξ
      constructor
      · intro hξ; exact ⟨hξ.1, (hiff ξ hξ).mpr (h0 ξ hξ), hξ.2.2⟩
      · intro hξ; exact ⟨hξ.1, hηη'.trans hξ.2.1, hξ.2.2⟩
    have heq := hL.uniq K F D V hGS η hηV η hηV η' hη'V le_rfl hηη' hηS hη'S hceq
    rw [← heq] at hu
    apply h1η
    rw [hgen η hηV hRη]
    have : (1 : K) = (⟨g⁻¹, hu.2.2⟩ : η) • g := by
      rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hg0).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hwpos := weightedOrderSum_pos hfin hw hnn hpos
  obtain ⟨M, hM⟩ := exists_nat_ge ((N : ℚ) / weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w g)
  have hgM : g ^ M ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := pow_mem_boundaryMonoid (boundaryIdealWithDivisors_subset p F D R) (hmono R hR le_rfl) M
  have hw' : weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w (g ^ M) = M * weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w g :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder.weightedOrderSum_pow hfin M fun ξ => ord_pow hLo (isChartPoint_of_mem hVv ξ.2.1) ξ.2.2.2 (boundaryIdealWithDivisors_subset p F D _)
      (hmono ξ.1 ξ.2.1 (hRη.trans ξ.2.2.1)) M
  have hWeightedOrderPow : (N : ℚ) ≤ weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w (g ^ M) := by
    rw [hw']; rwa [div_le_iff₀ hwpos] at hM
  have hgS : g ^ M ∈ starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N R := Submodule.subset_span ⟨hgM, fun _ => hWeightedOrderPow⟩
  rw [hg] at hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  refine ⟨hfR, M, ?_⟩
  rw [smul_pow]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hgS)
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
