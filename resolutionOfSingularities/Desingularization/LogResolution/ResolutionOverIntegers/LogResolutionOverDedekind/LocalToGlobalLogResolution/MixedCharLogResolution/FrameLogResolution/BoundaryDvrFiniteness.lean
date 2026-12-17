import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing

variable {p : CohenPowerSeriesBase.{u}} {L : Type u} [Field L] [Algebra (PowerSeriesBaseRing.{u} p) L]

theorem isNormalVariety_and_isCoherentIdeal_pullback (F : EquivariantBoundaryVariety (PowerSeriesBaseRing.{u} p) L 0) {j0 : IdealSheaf (PowerSeriesBaseRing.{u} p) L} (hq : IsCoherentIdeal F.X j0) :
    IsNormalVariety (normalizedBlowup F.X j0) ∧ IsCoherentIdeal (normalizedBlowup F.X j0) (pullback F.X F.π) := by
  have hv := (NormalizedBlowupProperties.normalizedBlowupProperties p).var F.var hq
  have hopen : IsOpenSubspace (normalizedBlowup F.X j0) (normalizedBlowup F.X j0) :=
    ⟨subset_rfl, fun R hR => (NormalizedBlowupProperties.varietyProperties p).pt hv.1 hR⟩
  exact ⟨hv.1, ((NormalizedBlowupProperties.idealSheafAxioms p).pull_idl F.var hopen hv.2.1.1 F.idl).1⟩

theorem finite_discreteValuationRings_over_boundary (F : EquivariantBoundaryVariety (PowerSeriesBaseRing.{u} p) L 0) {j0 : IdealSheaf (PowerSeriesBaseRing.{u} p) L} (hq : IsCoherentIdeal F.X j0) :
    {ξ | ξ ∈ normalizedBlowup F.X j0 ∧ IsDiscreteValuationRing ξ ∧ (1 : L) ∉ pullback F.X F.π ξ}.Finite := by
  obtain ⟨hW', hI⟩ := isNormalVariety_and_isCoherentIdeal_pullback F hq
  obtain ⟨⟨s, hsfin, -, hsch, hWs⟩, -⟩ := id hW'
  have hsub : ∀ A ∈ s, spec A ⊆ normalizedBlowup F.X j0 := fun A hA R hR => by
    rw [hWs]
    exact Set.mem_biUnion hA hR
  have hfin : ∀ A ∈ s,
      {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ (1 : L) ∉ pullback F.X F.π ξ}.Finite := by
    intro A hA
    obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hgen⟩ := hI A (hsch A hA) (hsub A hA)
    refine ((NormalizedBlowupProperties.krullDomainProperties p).fin ((NormalizedBlowupProperties.specAxioms p).chart (hsch A hA)).1 (hSA hfS) hf0).subset ?_
    rintro ξ ⟨hξA, hd, h1⟩
    refine ⟨hξA, hd, fun hu => h1 ?_⟩
    rw [hgen ξ hξA]
    have h1f : (1 : L) = (⟨f⁻¹, hu.2.2⟩ : ξ) • f := by
      change (1 : L) = f⁻¹ * f
      rw [inv_mul_cancel₀ hu.2.1]
    rw [h1f]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hfS)
  refine (hsfin.biUnion hfin).subset ?_
  rintro ξ ⟨hξ, hd, h1⟩
  rw [hWs] at hξ
  obtain ⟨A, hA, hξA⟩ := Set.mem_iUnion₂.1 hξ
  exact Set.mem_biUnion hA ⟨hξA, hd, h1⟩

theorem exists_ne_zero_mem_pullback (F : EquivariantBoundaryVariety (PowerSeriesBaseRing.{u} p) L 0) {j0 : IdealSheaf (PowerSeriesBaseRing.{u} p) L} (hq : IsCoherentIdeal F.X j0)
    {ξ : Subalgebra (PowerSeriesBaseRing.{u} p) L} (hξ : ξ ∈ normalizedBlowup F.X j0) :
    ∃ e ∈ pullback F.X F.π ξ, e ∈ ξ ∧ e ≠ 0 := by
  obtain ⟨hW', hI⟩ := isNormalVariety_and_isCoherentIdeal_pullback F hq
  obtain ⟨A, hA, hξA, hAW⟩ := (NormalizedBlowupProperties.varietyProperties p).pt hW' hξ
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hgen⟩ := hI A hA hAW
  refine ⟨f, ?_, ((NormalizedBlowupProperties.specAxioms p).spec_iff.1 hξA).2.1 (hSA hfS), hf0⟩
  rw [hgen ξ hξA]
  exact Submodule.subset_span hfS

theorem pullback_eq_spanIn_pullback_of_le (F : EquivariantBoundaryVariety (PowerSeriesBaseRing.{u} p) L 0) {j0 : IdealSheaf (PowerSeriesBaseRing.{u} p) L} (hq : IsCoherentIdeal F.X j0)
    {T ξ : Subalgebra (PowerSeriesBaseRing.{u} p) L} (hT : T ∈ normalizedBlowup F.X j0) (hξ : ξ ∈ normalizedBlowup F.X j0) (hle : T ≤ ξ) :
    pullback F.X F.π ξ = spanIn ξ (pullback F.X F.π T) :=
  (NormalizedBlowupProperties.idealSheafAxioms p).gen (isNormalVariety_and_isCoherentIdeal_pullback F hq).1 (isNormalVariety_and_isCoherentIdeal_pullback F hq).2 hT hξ hle

theorem exists_eq_mul_of_mem_spanIn_spanIn_singleton {k : Type u} [CommRing k] [Algebra k L] {T ξ : Subalgebra k L} (hle : T ≤ ξ)
    {g e : L} (he : e ∈ spanIn ξ (spanIn T {g})) : ∃ r : ξ, e = r * g := by
  have hsp : (Submodule.span ξ (spanIn T {g}) : Submodule ξ L) ≤ Submodule.span ξ {g} :=
    Submodule.span_le.2 (by
      intro z hz
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact Submodule.mem_span_singleton.2 ⟨⟨t, hle t.2⟩, rfl⟩)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hsp he)
  exact ⟨r, hr.symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound
