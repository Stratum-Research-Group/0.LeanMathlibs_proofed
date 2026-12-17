import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CotangentLinearIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceGeneralizationOfRegularLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.OpennessOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealGenerators end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice

open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NonUnitsGeneration
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NonUnitsGeneration.nonUnitsIn_eq_spanIn_of_span_eq_maximalIdeal {R : Subalgebra k K} [IsLocalRing R] (T : Set R) (h : Ideal.span T = maximalIdeal R) :
    nonUnitsIn R = spanIn R (Subtype.val '' T) := by
  ext f
  constructor
  · rintro ⟨hf, hnu⟩
    have hm : (⟨f, hf⟩ : R) ∈ maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit]
      exact hnu
    rw [← h] at hm
    exact (MonomialDegreeIdeal.coe_mem_spanIn_iff T ⟨f, hf⟩).2 hm
  · intro hf
    have hfR : f ∈ R := spanIn_subset (by rintro _ ⟨z, -, rfl⟩; exact z.2) hf
    have h2 := (MonomialDegreeIdeal.coe_mem_spanIn_iff T ⟨f, hfR⟩).1 hf
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit] at h2
    exact ⟨hfR, h2⟩

end

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NonUnitsGeneration.not_isUnitIn_of_residue_eq_zero {z : η} (hz : ρ z = 0) : ¬ IsUnitIn η (z : L) := by
  rintro ⟨-, h0, hi⟩
  have hone : z * ⟨(z : L)⁻¹, hi⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ h0])
  have h1 := congrArg ρ hone
  rw [map_mul, hz, zero_mul, map_one] at h1
  exact zero_ne_one h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NonUnitsGeneration.ker_residueOnImage_localization_eq_span {x R : Subalgebra Λ L} (hx : x ≤ η) (hR : R ≤ η) (hxR : x ≤ R)
    (hloc : ∀ z ∈ R, ∃ a ∈ x, ∃ b ∈ x, IsUnitIn R b ∧ z = a / b)
    {c : ℕ} (g : Fin c → x) (hg : Ideal.span (Set.range g) = RingHom.ker (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage η ρ hx).toRingHom) :
    RingHom.ker (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage η ρ hR).toRingHom = Ideal.span (Set.range (fun k => (⟨g k, hxR (g k).2⟩ : R))) := by
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker] at hz
    have hz' : ρ ⟨z, hR z.2⟩ = 0 := by
      have hv := congrArg Subtype.val hz
      simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.coe_residueOnImage] using hv
    obtain ⟨a, ha, b, hb, hbu, hzab⟩ := hloc z z.2
    have hza : (⟨a, ha⟩ : x) ∈ RingHom.ker (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage η ρ hx).toRingHom := by
      rw [RingHom.mem_ker]
      apply Subtype.ext
      show ρ ⟨a, hx ha⟩ = 0
      have e : (⟨a, hx ha⟩ : η) = ⟨z, hR z.2⟩ * ⟨b, hx hb⟩ :=
        Subtype.ext (by simp only [Subalgebra.coe_mul]; rw [hzab, div_mul_cancel₀ _ hbu.2.1])
      rw [e, map_mul, hz', zero_mul]
    rw [← hg, Ideal.mem_span_range_iff_exists_fun] at hza
    obtain ⟨l, hl⟩ := hza
    have hbi : b⁻¹ ∈ R := hbu.2.2
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun k => ⟨(l k : L) * b⁻¹, mul_mem (hxR (l k).2) hbi⟩, Subtype.ext ?_⟩
    have hl' := congrArg Subtype.val hl
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at hl' ⊢
    rw [hzab, ← hl', div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : g k ∈ RingHom.ker (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage η ρ hx).toRingHom :=
      hg ▸ Ideal.subset_span ⟨k, rfl⟩
    rw [RingHom.mem_ker] at hk
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hv := congrArg Subtype.val hk
    apply Subtype.ext
    simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.coe_residueOnImage] using hv

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NonUnitsGeneration
