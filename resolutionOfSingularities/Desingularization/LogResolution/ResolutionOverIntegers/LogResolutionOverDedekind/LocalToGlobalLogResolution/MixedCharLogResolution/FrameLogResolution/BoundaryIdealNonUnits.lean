import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueImageRegularNormal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_nonUnitsIn_iff_mem_span_boundaryEquation {R O' : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R] {πR : Set K}
    (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (hRO : R ≤ O') (hloc : IsLocalizationOf R O')
    (hval : ∀ x : K, x ∈ O' ∨ x⁻¹ ∈ O') (hπ : spanIn R πR ⊆ nonUnitsIn O') :
    ∃ j, C.boundaryEquation j ∈ nonUnitsIn O' ∧ ∀ f : R, (f : K) ∈ nonUnitsIn O' ↔ f ∈ Ideal.span {(⟨C.boundaryEquation j, boundaryEquation_mem C hS j⟩ : R)} := by
  obtain ⟨j, hj⟩ := exists_boundaryEquation_mem_nonUnitsIn C hS hRO hπ
  have hx := boundaryEquation_mem C hS
  have hQ : (Ideal.span {(⟨C.boundaryEquation j, hx j⟩ : R)}).IsPrime := by
    have := isPrime_span_image_comp_inl (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim {j}
    rwa [Set.image_singleton] at this
  refine ⟨j, hj, fun f => ⟨mem_span_singleton_of_mem_nonUnitsIn hRO hloc hval (hx j) (Units.ne_zero (C.e j)) hj hQ f, fun hf => ?_⟩⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  refine ⟨Subalgebra.mul_mem _ (hRO c.2) hj.1, fun hU => hj.2 ⟨hj.1, Units.ne_zero (C.e j), ?_⟩⟩
  have hc0 : (c : K) ≠ 0 := fun h0 => hU.2.1 (by show (c : K) * C.boundaryEquation j = 0; rw [h0, zero_mul])
  have : (C.boundaryEquation j)⁻¹ = (c : K) * ((c : K) * C.boundaryEquation j)⁻¹ := by field_simp
  rw [this]; exact Subalgebra.mul_mem _ (hRO c.2) hU.2.2

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) {R O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hRX : R ∈ F.X) {i : Fin m} (hO' : O' ∈ D i) (hRO : R ≤ O') (hOl : IsLocalSubalgebra O') :
    spanIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors F.π D R) ⊆ nonUnitsIn O' := by
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hN : ∀ T : Set K, T ⊆ nonUnitsIn O' → spanIn R T ⊆ nonUnitsIn O' := fun T hT z hz => by
    rw [← hb.nonU_add hOl]
    exact QuasiProjectiveNormalizedBlowup.spanIn_subset_spanIn_of_le hRO (QuasiProjectiveNormalizedBlowup.spanIn_subset_of_subset (fun t ht => Submodule.subset_span (hT ht)) hz)
  have hπR : F.π R ⊆ R := ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset F.var F.idl hRX
  have hgen : {f | ∃ a ∈ F.π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} ⊆ nonUnitsIn O' := by
    rintro _ ⟨a, ha, b, hb', rfl⟩
    have hbO : b ∈ nonUnitsIn O' := hb'.2 O' (Set.mem_iUnion.2 ⟨i, hO'⟩) hRO
    have haO : a ∈ O' := hRO (hπR ha)
    refine ⟨Subalgebra.mul_mem _ haO hbO.1, fun hU => hbO.2 ⟨hbO.1, fun h0 => hU.2.1 (by rw [h0, mul_zero]), ?_⟩⟩
    have : b⁻¹ = a * (a * b)⁻¹ := by
      have ha0 : a ≠ 0 := fun h0 => hU.2.1 (by rw [h0, zero_mul])
      field_simp
    rw [this]; exact Subalgebra.mul_mem _ haO hU.2.2
  exact hN _ (hN _ hgen)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
