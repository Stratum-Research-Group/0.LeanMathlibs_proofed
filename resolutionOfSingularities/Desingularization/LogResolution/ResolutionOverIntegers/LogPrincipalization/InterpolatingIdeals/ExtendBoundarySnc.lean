import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogRegularityBoundaryExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalInSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IntLocalizationToricProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.SncExtendBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceOrthant
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  have hy0 : y ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    field_simp
  rw [e]
  exact R.mul_mem hy h.2.2

theorem isSncAt_of_isLogRegular_of_one_mem {π : IdealSheaf k K} {R : Subalgebra k K} (hG : IsLogRegular π R) (h1 : (1 : K) ∈ π R) : IsSncAt π R := by
  obtain ⟨C⟩ := hG
  obtain ⟨a₀, ha₀, hsat, hrad⟩ := C.bdry
  have h1r : (1 : K) ∈ radicalIn R (π R) := ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at h1r
  obtain ⟨-, n, hn⟩ := h1r
  rw [one_pow] at hn
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  have hm := C.mem a₀ ha₀
  set m : K := ((∏ i, C.e i ^ a₀ i : Kˣ) : K) with hmdef
  have hm0 : m ≠ 0 := Units.ne_zero _
  have hmU : IsUnitIn R m := by
    refine ⟨hm, hm0, ?_⟩
    have hc' : (c : K) * m = 1 := hc
    have e : m⁻¹ = (c : K) := (eq_inv_of_mul_eq_one_left hc').symm
    rw [e]
    exact c.2
  have hpow : ∀ a b : Fin C.r → ℤ, ((∏ i, C.e i ^ (a + b) i : Kˣ) : K) =
      ((∏ i, C.e i ^ a i : Kˣ) : K) * ((∏ i, C.e i ^ b i : Kˣ) : K) := by
    intro a b
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 2
    funext i
    rw [Pi.add_apply, zpow_add]
  have hnsm : ∀ (N : ℕ) (a : Fin C.r → ℤ), ((∏ i, C.e i ^ (N • a) i : Kˣ) : K) =
      ((∏ i, C.e i ^ a i : Kˣ) : K) ^ N := by
    intro N a
    induction N with
    | zero => simp
    | succ N ih => rw [succ_nsmul, hpow, ih, pow_succ]
  have hQ0 : ∀ a ∈ C.Q, a = 0 := by
    intro a ha
    obtain ⟨N, hN⟩ := hsat a ha
    have e : ((∏ i, C.e i ^ (N • a₀) i : Kˣ) : K) =
        ((∏ i, C.e i ^ a i : Kˣ) : K) * ((∏ i, C.e i ^ (N • a₀ - a) i : Kˣ) : K) := by
      rw [← hpow, add_sub_cancel]
    have hU : IsUnitIn R ((∏ i, C.e i ^ (N • a₀) i : Kˣ) : K) := by
      rw [hnsm]
      refine ⟨R.pow_mem hmU.1 N, pow_ne_zero _ hm0, ?_⟩
      rw [← inv_pow]
      exact R.pow_mem hmU.2.2 N
    rw [e] at hU
    have hua := isUnitIn_of_isUnitIn_mul (C.mem a ha) (C.mem _ hN) hU
    refine C.inj a ha 0 C.Q.zero_mem _ hua ?_
    simp
  have hall : ∀ b : Fin C.r → ℤ, b = 0 := by
    intro b
    have hb : b ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by
      rw [C.gen]
      exact AddSubgroup.mem_top b
    induction hb using AddSubgroup.closure_induction with
    | mem x hx => exact hQ0 x hx
    | zero => rfl
    | add x y _ _ hx hy => rw [hx, hy, add_zero]
    | neg x _ hx => rw [hx, neg_zero]
  refine ⟨C, fun a => ?_⟩
  rw [hall a]
  exact ⟨fun _ _ => le_rfl, fun _ => C.Q.zero_mem⟩

theorem map_mem_spanIn_image {K' : Type u} [Field K'] [Algebra k K'] (φ : K →ₐ[k] K') {R : Subalgebra k K}
    {R' : Subalgebra k K'} (hR : ∀ x ∈ R, φ x ∈ R') {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    φ x ∈ spanIn R' (φ '' S) := by
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : φ (c • a) = (⟨φ c, hR c c.2⟩ : R') • φ a := by
      change φ ((c : K) * a) = φ (c : K) * φ a
      exact map_mul _ _ _
    rw [e]
    exact Submodule.smul_mem _ _ ha

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.SncExtendBoundary
