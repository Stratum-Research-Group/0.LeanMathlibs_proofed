import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.TwoFamilyChains
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.ChartRadius

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalRing_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : IsLocalRing R := by
  obtain ⟨p, hp, rfl⟩ := h
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isLocalRing_of_isLocalSubalgebra (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_localizationAt hp)

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ V : Subalgebra k K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Dominates V O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) :=
    IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

theorem eq_of_dominates {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R R₀ : Subalgebra k K} (hR : R ∈ W) (hR₀ : R₀ ∈ W)
    (hd : Dominates R R₀) : R = R₀ := by
  obtain ⟨s, -, -, -, hWs⟩ := hW.1
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, -, hRA⟩ := hR'
  have := isLocalRing_of_mem_spec hRA
  obtain ⟨V, hV, hVR⟩ := exists_valuationSubalgebra_dominates R
  exact hW.2 R hR R₀ hR₀ V hV hVR (dominates_trans hVR hd)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.ChartRadius
