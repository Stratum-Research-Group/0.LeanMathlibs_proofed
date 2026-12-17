import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

theorem isLocalization_away {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    letI := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A f)).toRingHom.toAlgebra
    IsLocalization.Away (⟨f, hf⟩ : A) (away A f) := by
  letI := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A f)).toRingHom.toAlgebra
  have hinv : f⁻¹ ∈ away A f := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away A f
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹ ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
    show f ^ n * f⁻¹ ^ n = 1
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hf h0).1 hz
    refine ⟨(⟨f ^ n * z, hn⟩, ⟨⟨f, hf⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show z * f ^ n = f ^ n * z
    ring
  · intro a b h
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    have : a = b := Subtype.ext h'
    rw [this]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator
