import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FiberResidueMapSurjective
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace FiberResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_eq_compositeResidueMap {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) : P.fiberResidueMap = compositeResidueMap P.ξη P.ρ P.ρX := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_apply {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : P.ξ) :
    P.fiberResidueMap x = P.ρX ⟨P.ρ ⟨(x : D.Hp.K), P.ξη x.2⟩, ⟨⟨(x : D.Hp.K), P.ξη x.2⟩, x.2, rfl⟩⟩ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_surjective {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) : Function.Surjective P.fiberResidueMap := by
  intro y
  obtain ⟨z, rfl⟩ := P.ρXsurj y
  obtain ⟨w, hw, hwz⟩ := Subalgebra.mem_map.mp z.2
  refine ⟨⟨(w : D.Hp.K), hw⟩, ?_⟩
  rw [fiberResidueMap_apply]
  congr 1
  apply Subtype.ext
  simp only
  rw [← hwz]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.add_mem_nonUnitsIn_fiberPoint {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {a b : D.Hp.K} (ha : a ∈ nonUnitsIn P.ξ) (hb : b ∈ nonUnitsIn P.ξ) :
    a + b ∈ nonUnitsIn P.ξ := by
  rw [P.ξgen] at ha hb ⊢
  exact Submodule.add_mem _ ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_eq_zero_iff {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : P.ξ) : P.fiberResidueMap x = 0 ↔ ¬ IsUnitIn P.ξ (x : D.Hp.K) := by
  rw [fiberResidueMap_apply, P.ρXker]
  simp only
  apply not_congr
  set x' : P.η := ⟨(x : D.Hp.K), P.ξη x.2⟩ with hx'
  constructor
  · rintro ⟨-, hne, hinv⟩
    obtain ⟨w, hw, hwz⟩ := Subalgebra.mem_map.mp hinv
    have hw' : ((w : P.η) : D.Hp.K) ∈ P.ξ := hw
    have h1 : P.ρ (x' * w - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hwz, mul_inv_cancel₀ hne, sub_self]
    have hnu : ¬ IsUnitIn P.η ((x : D.Hp.K) * (w : D.Hp.K) - 1) := by
      have := (P.ker (x' * w - 1)).mp h1
      simp [hx'] at this; exact this
    have hxw : (x : D.Hp.K) * (w : D.Hp.K) ∈ P.ξ := P.ξ.mul_mem x.2 hw'
    have hu : IsUnitIn P.ξ ((x : D.Hp.K) * (w : D.Hp.K)) := by
      by_contra hc
      have h2 : 1 - (x : D.Hp.K) * (w : D.Hp.K) ∈ nonUnitsIn P.ξ := by
        refine ⟨P.ξ.sub_mem P.ξ.one_mem hxw, fun hu2 => hnu ?_⟩
        have := isUnitIn_neg (isUnitIn_mono P.ξη hu2)
        simpa using this
      have h3 := add_mem_nonUnitsIn_fiberPoint P ⟨hxw, hc⟩ h2
      simp only [add_sub_cancel] at h3
      exact h3.2 (isUnitIn_one _)
    have hx0 : (x : D.Hp.K) ≠ 0 := by
      intro h0; apply hu.2.1; rw [h0, zero_mul]
    have hw0 : (w : D.Hp.K) ≠ 0 := by
      intro h0; apply hu.2.1; rw [h0, mul_zero]
    refine ⟨x.2, hx0, ?_⟩
    have : (x : D.Hp.K)⁻¹ = (w : D.Hp.K) * ((x : D.Hp.K) * (w : D.Hp.K))⁻¹ := by
      field_simp
    rw [this]
    exact P.ξ.mul_mem hw' hu.2.2
  · rintro ⟨-, hx0, hinv⟩
    have hxη : IsUnitIn P.η (x' : D.Hp.K) := isUnitIn_mono P.ξη ⟨x.2, hx0, hinv⟩
    have hne : P.ρ x' ≠ 0 := fun h => ((P.ker x').mp h) hxη
    refine ⟨⟨x', x.2, rfl⟩, hne, ?_⟩
    let y : P.η := ⟨(x : D.Hp.K)⁻¹, P.ξη hinv⟩
    have hy : P.ρ x' * P.ρ y = 1 := by
      rw [← map_mul]
      have : x' * y = 1 := Subtype.ext (by simp [x', y, hx0])
      rw [this, map_one]
    have : (P.ρ x')⁻¹ = P.ρ y := inv_eq_of_mul_eq_one_right hy
    rw [this]
    exact ⟨y, hinv, rfl⟩

end FiberResidueMap
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
