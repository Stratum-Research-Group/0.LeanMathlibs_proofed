import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentBoundaryEquation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem localizationAt_residueBoundaryEquation_mem_traceDivisors {K KH : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ} {D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D)
    {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hO : O ∈ D 0) {ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH} (hρ : IsResidueMap O ρ)
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRX : R ∈ F.X) (hR1 : (1 : K) ∈ F.π R) (hRO : R ≤ O)
    (hSpt : IsChartPoint (residueSubalgebra O ρ R)) (C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors F.π D R)) (hC : IsPositiveOrthant C) (i₀ : Fin C.r)
    (hk : ∀ f : R, (f : K) ∈ nonUnitsIn O ↔ f ∈ Ideal.span {(⟨C.boundaryEquation i₀, boundaryEquation_mem C hC i₀⟩ : R)})
    (j : Fin C.r) (hj : j ≠ i₀) :
    (Ideal.span {residueMapOnSubring ρ hRO ⟨C.boundaryEquation j, boundaryEquation_mem C hC j⟩}).IsPrime ∧
      ∃ i, localizationAt (residueSubalgebra O ρ R) (Ideal.span {residueMapOnSubring ρ hRO ⟨C.boundaryEquation j, boundaryEquation_mem C hC j⟩}) ∈ traceDivisors F D O ρ i := by
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨A, hA, hRA, -⟩ := hv.pt F.var hRX
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  have hx := boundaryEquation_mem C hC
  set φ := residueMapOnSubring ρ hRO with hφ
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hxR', rfl⟩ := ResidueMapOnSubring.mem_residueSubalgebra.1 hz
    exact ⟨⟨x, hxR'⟩, Subtype.ext (by rw [coe_residueMapOnSubring_apply])⟩
  have hi₀O : C.boundaryEquation i₀ ∈ nonUnitsIn O := (hk ⟨C.boundaryEquation i₀, hx i₀⟩).2 (Ideal.mem_span_singleton_self _)
  have hφi₀ : φ (maximalIdealGenerators C hx (Sum.inl i₀)) = 0 := Subtype.ext ((hρ.2 ⟨C.boundaryEquation i₀, hRO (hx i₀)⟩).2 hi₀O.2)
  have hQ := isPrime_span_image_comp_inl (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) (span_maximalIdealGenerators C hC) C.dim {i₀, j}
  have hker : RingHom.ker φ ≤ Ideal.span ((fun i => maximalIdealGenerators C hx (Sum.inl i)) '' {i₀, j}) := by
    intro f hf
    have h0 : ρ ⟨f, hRO f.2⟩ = 0 := by
      have := congrArg Subtype.val (RingHom.mem_ker.1 hf); rw [coe_residueMapOnSubring_apply] at this; exact this
    have hfi : f ∈ Ideal.span {(⟨C.boundaryEquation i₀, hx i₀⟩ : R)} := (hk f).1 ⟨hRO f.2, (hρ.2 _).1 h0⟩
    exact Ideal.span_mono (by rintro _ rfl; exact ⟨i₀, Or.inl rfl, rfl⟩) hfi
  have hmap : (Ideal.span ((fun i => maximalIdealGenerators C hx (Sum.inl i)) '' {i₀, j})).map φ = Ideal.span {φ ⟨C.boundaryEquation j, hx j⟩} := by
    rw [Ideal.map_span]
    simp only [Set.image_pair]
    rw [hφi₀, Ideal.span_insert_zero]
    rfl
  have hIp : (Ideal.span {φ ⟨C.boundaryEquation j, hx j⟩}).IsPrime := by
    rw [← hmap]; exact Ideal.map_isPrime_of_surjective hsurj hker
  refine ⟨hIp, ?_⟩
  obtain ⟨k, O', hO', hRO', hkj⟩ := exists_component_nonUnitsIn_eq_span_boundaryEquation p F hD hRX hR1 C hC j
  have hxj : ¬ (⟨C.boundaryEquation j, hx j⟩ : R) ∈ Ideal.span {(⟨C.boundaryEquation i₀, hx i₀⟩ : R)} := by
    rw [mem_span_singleton_iff_mem_spanIn]; exact SncCoordinateDrop.boundaryEquation_notMem_spanIn hpt C hC hj
  have hO'ne : O' ≠ O := by
    rintro rfl
    exact hxj ((hk _).1 ((hkj _).2 (Ideal.mem_span_singleton_self _)))
  obtain ⟨i, rfl⟩ : ∃ i : Fin m, k = i.succ := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | h
    · exact absurd ((hD.2 R hRX hR1).2 0 ⟨hO', hRO'⟩ ⟨hO, hRO⟩) hO'ne
    · exact h
  obtain ⟨hR'O, hS'⟩ := residueSubalgebra_localizationAt_comap hρ hRO hIp
  have hR'spec : localizationAt R ((Ideal.span {φ ⟨C.boundaryEquation j, hx j⟩}).comap (residueMapOnSubring ρ hRO)) ∈ spec R :=
    ⟨_, Ideal.IsPrime.comap _, rfl⟩
  obtain ⟨hR'X, hRR'⟩ := (hv.gen F.var hRX).1 hR'spec
  have hR'1 := one_mem_ideal_of_le hv F.var ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).self F).2.1 hRX hR'X hRR' hR1
  have hR'O' : localizationAt R ((Ideal.span {φ ⟨C.boundaryEquation j, hx j⟩}).comap (residueMapOnSubring ρ hRO)) ≤ O' := by
    refine Algebra.adjoin_le (Set.union_subset (fun z hz => hRO' hz) ?_)
    rintro _ ⟨b, hb, rfl⟩
    have hbU : IsUnitIn O' (b : K) := by
      by_contra hn
      apply hb
      have hbI := (hkj b).1 ⟨hRO' b.2, hn⟩
      rw [Ideal.mem_comap, ← hφ, ← hmap]
      exact Ideal.mem_map_of_mem _ (Ideal.span_mono (by rintro _ rfl; exact ⟨j, Or.inr rfl, rfl⟩) hbI)
    exact hbU.2.2
  have hne0 : ((φ ⟨C.boundaryEquation j, hx j⟩ : residueSubalgebra O ρ R) : KH) ≠ 0 := by
    intro h0
    rw [coe_residueMapOnSubring_apply] at h0
    exact hxj ((hk _).1 ⟨hRO (hx j), (hρ.2 _).1 h0⟩)
  exact ⟨i, _, hR'X, hR'1, hR'O, ⟨O', hO', hO'ne, hR'O'⟩, hS'.symm, isDVRSubalgebra_localizationAt_span_singleton hSpt hne0 hIp⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical
