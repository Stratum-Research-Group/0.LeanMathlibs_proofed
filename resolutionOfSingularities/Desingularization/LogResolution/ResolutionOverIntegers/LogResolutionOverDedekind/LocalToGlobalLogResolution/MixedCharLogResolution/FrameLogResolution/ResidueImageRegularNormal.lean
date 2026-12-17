import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryEquations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueMapOnSubring
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem residueImageRegularNormalOffBoundary : ResidueImageRegularNormalOffBoundary.{u} p := by
  intro K _ _ _ F hF m D hD hS O hO KH _ _ _ ρ hρ R hRX hR1 hRO
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
  obtain ⟨A, hA, hRA, hAX⟩ := hv.pt F.var hRX
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  have hOA : O ∈ spec A := hv.chart_mem F.var hAX hOX (hAR.trans hRO)
  have hOR : O ∈ spec R := hb.mid hOA hAR hRO
  have hloc : IsLocalizationOf R O := ((hb.spec_iff).1 hOR).2
  have hOl : IsLocalSubalgebra O := ((hb.spec_iff).1 hOR).1
  obtain ⟨⟨C, hC⟩, -⟩ := hD.2 R hRX hR1
  have hN : ∀ T : Set K, T ⊆ nonUnitsIn O → spanIn R T ⊆ nonUnitsIn O := fun T hT z hz => by
    rw [← hb.nonU_add hOl]
    exact QuasiProjectiveNormalizedBlowup.spanIn_subset_spanIn_of_le hRO (QuasiProjectiveNormalizedBlowup.spanIn_subset_of_subset (fun t ht => Submodule.subset_span (hT ht)) hz)
  have hπR : F.π R ⊆ R := ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset F.var F.idl hRX
  have hgen : {f | ∃ a ∈ F.π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} ⊆ nonUnitsIn O := by
    rintro _ ⟨a, ha, b, hb', rfl⟩
    have hbO : b ∈ nonUnitsIn O := hb'.2 O (Set.mem_iUnion.2 ⟨0, hO⟩) hRO
    have haO : a ∈ O := hRO (hπR ha)
    refine ⟨Subalgebra.mul_mem _ haO hbO.1, fun hU => hbO.2 ⟨hbO.1, fun h0 => hU.2.1 (by rw [h0, mul_zero]), ?_⟩⟩
    have : b⁻¹ = a * (a * b)⁻¹ := by
      have ha0 : a ≠ 0 := fun h0 => hU.2.1 (by rw [h0, zero_mul])
      field_simp
    rw [this]; exact Subalgebra.mul_mem _ haO hU.2.2
  have hπsub : spanIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors F.π D R) ⊆ nonUnitsIn O := hN _ (hN _ hgen)
  obtain ⟨i, hi⟩ := exists_boundaryEquation_mem_nonUnitsIn C hC hRO hπsub
  have hx : ∀ j, C.boundaryEquation j ∈ R := boundaryEquation_mem C hC
  have hx0 : C.boundaryEquation i ≠ 0 := Units.ne_zero (C.e i)
  have hQ : (Ideal.span {(⟨C.boundaryEquation i, hx i⟩ : R)}).IsPrime := by
    have := isPrime_span_image_comp_inl (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) (span_maximalIdealGenerators C hC) C.dim {i}
    rwa [Set.image_singleton] at this
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := hODVR.1
  have hρx : ρ ⟨C.boundaryEquation i, hRO (hx i)⟩ = 0 := (hρ.2 _).2 hi.2
  set φ : R →+* residueSubalgebra O ρ R := residueMapOnSubring ρ hRO with hφ
  have hker : RingHom.ker φ = Ideal.span {(⟨C.boundaryEquation i, hx i⟩ : R)} := by
    ext f
    rw [RingHom.mem_ker]
    constructor
    · intro h0
      have h0' : ρ ⟨f, hRO f.2⟩ = 0 := by
        have := congrArg Subtype.val h0
        rw [coe_residueMapOnSubring_apply] at this; exact this
      exact mem_span_singleton_of_mem_nonUnitsIn hRO hloc hval (hx i) hx0 hi hQ f ⟨hRO f.2, (hρ.2 _).1 h0'⟩
    · intro hf
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      apply Subtype.ext
      rw [coe_residueMapOnSubring_apply]
      show ρ ⟨(c : K) * C.boundaryEquation i, _⟩ = 0
      have e : (⟨(c : K) * C.boundaryEquation i, hRO (c * ⟨C.boundaryEquation i, hx i⟩).2⟩ : O) = ⟨c, hRO c.2⟩ * ⟨C.boundaryEquation i, hRO (hx i)⟩ := rfl
      rw [e, map_mul, hρx, mul_zero]
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hxR, rfl⟩ := mem_residueSubalgebra.1 hz
    exact ⟨⟨x, hxR⟩, Subtype.ext (by rw [coe_residueMapOnSubring_apply])⟩
  have e : (R ⧸ Ideal.span {(⟨C.boundaryEquation i, hx i⟩ : R)}) ≃+* residueSubalgebra O ρ R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hRreg : IsRegularLocalRing R := isRegularLocalRing (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) (span_maximalIdealGenerators C hC) C.dim
  have hli := (linearIndependent_toCotangent (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) (span_maximalIdealGenerators C hC) C.dim).comp (fun _ : Unit => Sum.inl i)
    (fun a b _ => Subsingleton.elim a b)
  obtain ⟨_, hregQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent (fun _ : Unit => maximalIdealGenerators C hx (Sum.inl i)) (fun _ => maximalIdealGenerators_mem_maximalIdeal C hC _) hli
  have hspan : Ideal.span (Set.range (fun _ : Unit => maximalIdealGenerators C hx (Sum.inl i))) = Ideal.span {(⟨C.boundaryEquation i, hx i⟩ : R)} := by
    rw [Set.range_const]; rfl
  rw [hspan] at hregQ
  have hreg : IsRegularLocalRing (residueSubalgebra O ρ R) := IsRegularLocalRing.of_ringEquiv e
  refine ⟨hreg, ?_⟩
  have hfrac : IsFractionField (residueSubalgebra O ρ R) := by
    intro z
    obtain ⟨o, rfl⟩ := hρ.1 z
    obtain ⟨a, ha, b, hb', hbU, hab⟩ := hloc.2 o o.2
    have hbO : IsUnitIn O b := ⟨hRO hb', hbU.2.1, hbU.2.2⟩
    have hρb : ρ ⟨b, hRO hb'⟩ ≠ 0 := fun h => (hρ.2 _).1 h hbO
    refine ⟨ρ ⟨a, hRO ha⟩, mem_residueSubalgebra.2 ⟨_, ha, rfl⟩, ρ ⟨b, hRO hb'⟩, mem_residueSubalgebra.2 ⟨_, hb', rfl⟩, hρb, ?_⟩
    refine eq_div_of_mul_eq hρb ?_
    have e2 : (o * ⟨b, hRO hb'⟩ : O) = ⟨a, hRO ha⟩ :=
      Subtype.ext (by show (o : K) * b = a; rw [hab, div_mul_cancel₀ _ hbU.2.1])
    exact (map_mul ρ o ⟨b, hRO hb'⟩).symm.trans (congrArg ρ e2)
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isFractionRing_of_isFractionField hfrac
  have : IsIntegrallyClosed (residueSubalgebra O ρ R) := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _
  intro z hz
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := residueSubalgebra O ρ R) (K := KH)).1 hz
  exact y.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
