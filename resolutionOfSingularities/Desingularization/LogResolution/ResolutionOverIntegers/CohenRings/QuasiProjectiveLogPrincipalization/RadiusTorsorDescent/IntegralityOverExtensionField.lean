import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorIntegrality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemma
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.IntegralityDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TorusTwistLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorPointDescent end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorPointDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LaurentTorsorIntegrality
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Polynomial
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LaurentTorsorIntegrality.exists_algebraMap_eq_of_isIntegral_of_transcendental {K K₂ : Type u} [Field K] [Field K₂] [Algebra K K₂] {T : K₂}
    (hT : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤) {y : K₂} (hy : IsIntegral K y) :
    ∃ z : K, algebraMap K K₂ z = y := by
  by_contra hne
  push Not at hne
  have hyT : y ∈ IntermediateField.adjoin K {T} := by rw [hadj]; exact IntermediateField.mem_top
  obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_simple_iff K y).1 hyT
  by_cases hg0 : aeval T g = 0
  · rw [hg0, div_zero] at hfg
    exact hne 0 (by rw [map_zero, hfg])
  set E := IntermediateField.adjoin K {y} with hE
  have hyE : y ∈ E := IntermediateField.mem_adjoin_simple_self K y
  let e : E := ⟨y, hyE⟩
  let P : E[X] := f.map (algebraMap K E) - C e * g.map (algebraMap K E)
  have hPT : aeval T P = 0 := by
    simp only [P, map_sub, map_mul, aeval_C, aeval_map_algebraMap]
    show aeval T f - y * aeval T g = 0
    rw [hfg, div_mul_cancel₀ _ hg0, sub_self]
  have hP0 : P ≠ 0 := by
    intro hP
    have hg : g ≠ 0 := by rintro rfl; exact hg0 (by simp)
    obtain ⟨i, hi⟩ : ∃ i, g.coeff i ≠ 0 := by
      by_contra h; push Not at h; exact hg (Polynomial.ext (by simpa using h))
    have hc := congrArg (fun Q : E[X] => ((Q.coeff i : E) : K₂)) hP
    simp only [P, coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at hc
    have hc' : algebraMap K K₂ (f.coeff i) - y * algebraMap K K₂ (g.coeff i) = 0 := by
      have := hc
      simpa using this
    apply hne (f.coeff i / g.coeff i)
    have hgi : algebraMap K K₂ (g.coeff i) ≠ 0 := (_root_.map_ne_zero _).2 hi
    rw [map_div₀, div_eq_iff hgi]
    exact (sub_eq_zero.1 hc')
  have halgE : IsAlgebraic E T := ⟨P, hP0, hPT⟩
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple hy
  exact hT (halgE.restrictScalars K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LaurentTorsorIntegrality.isIntegral_of_isIntegral_algebraMap_of_le_mapToExtensionField {k K K₂ : Type u} [CommRing k] [Field K] [Field K₂] [Algebra k K] [Algebra k K₂]
    [Algebra K K₂] [IsScalarTower k K K₂] {R : Subalgebra k K} {C : Subalgebra k K₂}
    (hC : C ≤ mapToExtensionField (K' := K₂) R) {z : K} (h : IsIntegral C (algebraMap K K₂ z)) : IsIntegral R z := by
  obtain ⟨P, hPm, hP⟩ := h
  have hpre : ∀ c : C, ∃ r : R, algebraMap K K₂ (r : K) = (c : K₂) := by
    intro c
    obtain ⟨r, hr, hrc⟩ := hC c.2
    exact ⟨⟨r, hr⟩, hrc⟩
  choose φf hφf using hpre
  have hinj := (algebraMap K K₂).injective
  let φ : C →+* R :=
    { toFun := φf
      map_one' := Subtype.ext (hinj (by rw [hφf]; simp))
      map_mul' := fun a b => Subtype.ext (hinj (by
        rw [hφf, MulMemClass.coe_mul, MulMemClass.coe_mul, map_mul, hφf, hφf]))
      map_zero' := Subtype.ext (hinj (by rw [hφf]; simp))
      map_add' := fun a b => Subtype.ext (hinj (by
        rw [hφf, AddMemClass.coe_add, AddMemClass.coe_add, map_add, hφf, hφf])) }
  refine ⟨P.map φ, hPm.map φ, hinj ?_⟩
  rw [eval₂_map, map_zero, hom_eval₂]
  have hc : (algebraMap K K₂).comp ((algebraMap R K).comp φ) = algebraMap C K₂ := by
    ext c; exact hφf c
  rw [hc]; exact hP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LaurentTorsorIntegrality
