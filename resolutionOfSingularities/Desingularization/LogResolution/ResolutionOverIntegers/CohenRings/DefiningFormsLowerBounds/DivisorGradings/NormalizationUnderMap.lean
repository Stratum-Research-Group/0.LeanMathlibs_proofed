import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosureHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealLevelPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Polynomial
universe u

variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.isIntegral_map_of_ringHom (f : L →+* M) {B : Subalgebra Λ L} {B2 : Subalgebra Λ M} (hB : ∀ b ∈ B, f b ∈ B2) {x : L}
    (hi : IsIntegral B x) : IsIntegral B2 (f x) := by
  obtain ⟨q, hqm, hq⟩ := hi
  let ψ : B →+* B2 := (f.comp (algebraMap B L)).codRestrict B2.toSubsemiring (fun b => hB _ b.2)
  refine ⟨q.map ψ, hqm.map ψ, ?_⟩
  rw [eval₂_map]
  have hc : (algebraMap B2 M).comp ψ = f.comp (algebraMap B L) := RingHom.ext fun b => rfl
  rw [hc, ← hom_eval₂, hq, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.isIntegral_map_of_isIntegral {ξ : Subalgebra Λ L} (φ : ξ →ₐ[Λ] M) {B : Subalgebra Λ L} (hB : B ≤ ξ) {x : L} (hx : x ∈ ξ)
    (hi : IsIntegral B x) : IsIntegral ((B.comap ξ.val).map φ) (φ ⟨x, hx⟩) := by
  obtain ⟨q, hqm, hq⟩ := hi
  let ι : B →+* ξ := (algebraMap B L).codRestrict ξ.toSubsemiring (fun b => hB b.2)
  let ψ : B →+* ((B.comap ξ.val).map φ) := ((φ : ξ →+* M).comp ι).codRestrict
    ((B.comap ξ.val).map φ).toSubsemiring (fun b => ⟨ι b, b.2, rfl⟩)
  refine ⟨q.map ψ, hqm.map ψ, ?_⟩
  rw [eval₂_map]
  have e1 : (algebraMap ((B.comap ξ.val).map φ) M).comp ψ = (φ : ξ →+* M).comp ι := RingHom.ext fun b => rfl
  have e2 : q.eval₂ ι ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    have h := hom_eval₂ q ι (ξ.val : ξ →+* L) ⟨x, hx⟩
    have e3 : (ξ.val : ξ →+* L).comp ι = algebraMap B L := RingHom.ext fun b => rfl
    rw [e3] at h
    simp only [ZeroMemClass.coe_zero]
    rw [show ((q.eval₂ ι ⟨x, hx⟩ : ξ) : L) = (ξ.val : ξ →+* L) (q.eval₂ ι ⟨x, hx⟩) from rfl, h]
    exact hq
  rw [e1]
  exact (hom_eval₂ q ι (φ : ξ →+* M) ⟨x, hx⟩).symm.trans (by rw [e2, map_zero])

variable [FaithfulSMul Λ M] [FaithfulSMul Λ L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.normalization_eq_of_le_of_le_normalization (hB : ChartAxioms Λ) {X Y : Subalgebra Λ M} (h1 : X ≤ Y) (h2 : Y ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization X) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization Y = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization X :=
  le_antisymm (NormalizedBlowupProperties.normalization_le hB h2 (NormalizedBlowupProperties.isNormal_normalization hB X)) (NormalizedBlowupProperties.normalization_mono hB h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.normalization_map_comap_normalization (hB : ChartAxioms Λ) {ξ : Subalgebra Λ L} (φ : ξ →ₐ[Λ] M) {B : Subalgebra Λ L}
    (hBξ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B ≤ ξ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B).comap ξ.val).map φ) =
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((B.comap ξ.val).map φ) := by
  have hB' : B ≤ ξ := (NormalizedClosure.le_normalization B).trans hBξ
  apply normalization_eq_of_le_of_le_normalization hB
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, NormalizedClosure.le_normalization B hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact NormalizationFinite.mem_normalization_iff.2 (isIntegral_map_of_isIntegral φ hB' y.2 (NormalizationFinite.mem_normalization_iff.1 hy))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.spanIn_singleton_eq_of_isUnitIn {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {u : K} (hu : IsUnitIn R u) :
    spanIn R {u} = (R : Set K) := by
  ext z
  constructor
  · intro hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact R.mul_mem c.2 hu.1
  · intro hz
    refine Submodule.mem_span_singleton.2 ⟨⟨z * u⁻¹, R.mul_mem hz hu.2.2⟩, ?_⟩
    show z * u⁻¹ * u = z
    rw [mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
