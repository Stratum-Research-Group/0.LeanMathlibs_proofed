import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.DifferentialsAndFlatness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.FractionRingTower
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.GoingDown
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.SeparableFactors
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityModPrime
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartKernelAndSeparabilityModPrime (p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime p := by
  intro Λ _ _ _ n S S' B _ _ _ _ _ _ _ t t' Φ ts E β xp hE hF hE' hF' ht hEp hdom hβ hM hxp hspan
  subst hEp
  obtain ⟨M, hMu, hsurj, hker⟩ := hM
  have hΦp : Φ (p : S) = (p : S') := map_natCast Φ p
  have hmin := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.ker_minimal_over_of_localization β (p : S') M hMu (by simpa [hΦp] using hker)
  have hΛ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.algebraMap_mem_span_prime_of_eq_zero t' hE' hF' Φ β p hdom hβ hmin
  have hp : ((p : ℕ) : B) = 0 := by simpa using hβ
  have h' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.map_eq_zero_of_aeval_fractionRing_eq_zero t' hE' hF' β p hp hmin
  have : Algebra.FiniteType Λ S' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.finiteType_of_aeval_finiteType t' hF'
  have : Algebra.EssFiniteType Λ (FractionRing B) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.essFiniteType_fractionRing β M hMu hsurj
  have hτ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.map_eq_zero_of_aeval_eq_zero_of_span_differentials t t' β xp hxp hspan h'
  have hinj := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.mem_span_prime_of_eq_zero ts hE hF t Φ β ht p hdom hβ hΛ hτ
  refine ⟨fun s => ⟨hinj s, fun hs => ?_⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.exists_separable_polynomial ts t Φ β ht p hβ xp hxp hspan⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hs
  rw [map_mul, map_mul, hβ, mul_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityModPrime
