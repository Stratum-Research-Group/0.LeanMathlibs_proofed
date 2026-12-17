import Desingularization.LogResolution.IsometricExtensions.CoeffNormBound
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries (Fin m) P) := NoZeroDivisors.to_isDomain _

instance instFaithfulSMulMvPowerSeries : FaithfulSMul P (MvPowerSeries (Fin m) P) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => by
    have := congrArg (MvPowerSeries.coeff (0 : Fin m →₀ ℕ)) h
    simpa [MvPowerSeries.algebraMap_apply] using this

lemma hasBoundedCoeffs_of_mem_spanRange {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖)
    {z : MvPowerSeries (Fin m) P} (hz : z ∈ spanRange Ψ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs z := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨_, hc h⟩
  | zero => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | add x y _ _ hx hy => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hx hy
  | smul c x _ hx => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul c hx

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds
