import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormRestrictToSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltRealization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter NNReal
universe u

theorem seminormPointLiftsToUntiltPoint_of_untiltFieldIsValued (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (hPS : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O), SeminormsRealizedByUntilts V κ)
    (hC : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O), UntiltFieldIsValued V) :
    SeminormPointLiftsToUntiltPoint Λ t κ p := by
  intro K _ _ _ O _ _ _ V hAC hF1 j F _ w hw hwp hwt
  obtain ⟨hwX, -, Rc, hRc, c⟩ := hw
  obtain ⟨A, hA, h1, hle1, hfr⟩ := exists_isNormalAffineChart_localization_of_isCentredAt F.var w hwX hRc c
  have : Algebra.FiniteType Λ A := (Subalgebra.fg_iff_finiteType _).1 hA.1
  have hpl : UntiltPointSubalgebra.restrictToSubalgebra w A (p : A) < 1 := by
    rw [← NNReal.coe_lt_coe, UntiltPointSubalgebra.restrictToSubalgebra_apply]
    push_cast
    exact hwp
  have htl : ∀ i, UntiltPointSubalgebra.restrictToSubalgebra w A (algebraMap Λ A (t i)) < 1 := fun i => by
    rw [← NNReal.coe_lt_coe, UntiltPointSubalgebra.restrictToSubalgebra_apply]
    exact hwt i
  obtain ⟨ξ, η₀, hξ, hn⟩ := hPS O V hAC hF1 Λ red e m s t φ hB A (UntiltPointSubalgebra.restrictToSubalgebra w A)
    (UntiltPointSubalgebra.isMulUltrametricSeminorm_restrictToSubalgebra w A h1) (UntiltPointSubalgebra.restrictToSubalgebra_le_one w A hle1) hpl htl
  exact UntiltPointSubalgebra.exists_untiltPoint_liesOver t V (hC O V) ξ hξ w A (fun a ha => h1 ha) hfr hwt η₀ (fun r => by rw [hn]; rfl)

theorem seminormPointLiftsToUntiltPoint_of_seminormsRealizedByUntilts (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (hPS : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O), SeminormsRealizedByUntilts V κ) :
    SeminormPointLiftsToUntiltPoint Λ t κ p :=
  seminormPointLiftsToUntiltPoint_of_untiltFieldIsValued Λ p κ red s t φ hB hPS fun _ _ _ _ V => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
