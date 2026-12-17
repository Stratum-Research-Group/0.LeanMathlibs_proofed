import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormRestrictToSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltSeminormRealization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltIntegralClosureOfNormBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_untiltPoint_liesOver_of_le_one (V : PerfectCompleteValuation p O) {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
    {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hAC : MonicPolynomialsHaveRoots V)
    (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) {R : Subalgebra Λ K} (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) (w : LocalSeminorm Λ K) (hw : w.R = ⊤)
    (h1 : ∀ a ∈ R, w.v a ≤ 1) (hp : w.v (p : K) < 1) (ht : ∀ i, w.v (algebraMap Λ K (t i)) < 1) :
    ∃ P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t, P.LiesOver w := by
  have hmem : ∀ x : K, x ∈ w.R := fun x => by
    rw [hw]
    exact Algebra.mem_top
  haveI : Algebra.FiniteType Λ R := (Subalgebra.fg_iff_finiteType _).1 hR.1
  have hpR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.restrictToSubalgebra w R (p : R) < 1 := by
    rw [← NNReal.coe_lt_coe, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.restrictToSubalgebra_apply]
    push_cast
    exact hp
  have htR : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.restrictToSubalgebra w R (algebraMap Λ R (t i)) < 1 := fun i => by
    rw [← NNReal.coe_lt_coe, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.restrictToSubalgebra_apply]
    exact ht i
  have hle : R ≤ w.R := fun a _ => hmem a
  obtain ⟨ξ, η₀, hξ, hn⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.seminormsRealizedByUntilts V κ hAC hF1 Λ red e m s t φ hB R
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.restrictToSubalgebra w R) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.isMulUltrametricSeminorm_restrictToSubalgebra w R hle) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.restrictToSubalgebra_le_one w R h1) hpR htR
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.exists_untiltPoint_liesOver t V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) ξ hξ w R (fun a _ => hmem a) ?_ ht η₀
    (fun r => by rw [hn]; rfl)
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hR.2.1 x
  exact ⟨a, ha, b, hb, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_ne_zero_of_point_eq_top w hw hb0, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltIntegralClosureOfNormBound
