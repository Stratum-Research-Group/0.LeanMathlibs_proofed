import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.IdealNormBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

section
variable {p : ℕ} [Fact p.Prime]
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

theorem exists_factor_untiltRing_of_untiltFieldNorm_le_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {S : Type u} [CommRing S] (g : S →+* UntiltField V ξ)
    (hg : ∀ s, untiltFieldNorm V ξ (g s) ≤ 1) :
    ∃ η : S →+* UntiltRing V ξ, ∀ s, algebraMap (UntiltRing V ξ) (UntiltField V ξ) (η s) = g s := by
  have hc := ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  haveI : IsDomain (UntiltRing V ξ) := hc.2.1
  have hinj : Function.Injective (algebraMap (UntiltRing V ξ) (UntiltField V ξ)) := IsFractionRing.injective _ _
  have h : ∀ s, ∃ y : UntiltRing V ξ, algebraMap (UntiltRing V ξ) (UntiltField V ξ) y = g s :=
    fun s => (hc.2.2.2.2.2.2 _).1 (hg s)
  choose f hf using h
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · apply hinj; rw [hf, map_one, map_one]
  · intro a b; apply hinj; rw [hf, map_mul, map_mul, hf, hf]
  · apply hinj; rw [hf, map_zero, map_zero]
  · intro a b; apply hinj; rw [hf, map_add, map_add, hf, hf]

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
