import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.IntegerFractions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoidSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound.UntiltPointOver
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound.exists_untilt_point_over (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra Λ (WittVector p O)] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {R : Subalgebra Λ K} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K) (hw : w.R = ⊤)
    (h1 : ∀ a ∈ R, w.v a ≤ 1) (hp : w.v (p : K) < 1) : ∃ P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K, P.LiesOver w := by
  obtain ⟨t, ht⟩ := hR.1
  have top : ∀ x : K, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have sub : ∀ a ∈ Algebra.adjoin ℤ (t : Set K), a ∈ R := by
    have hle' : Algebra.adjoin ℤ (t : Set K) ≤ (Algebra.adjoin Λ (t : Set K)).restrictScalars ℤ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    intro a ha
    rw [← ht]
    exact hle' ha
  haveI : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (t : Set K)) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset t)
  let w₀ : Algebra.adjoin ℤ (t : Set K) → ℝ≥0 := fun a => ⟨w.v a, w.nonneg a⟩
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w₀ := by
    refine ⟨Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w), Subtype.ext w.one,
      fun x y => Subtype.ext (w.mul _ (top _) _ (top _)), fun x y => ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    exact w.add _ (top _) _ (top _)
  have hle : ∀ x, w₀ x ≤ 1 := fun x => by
    rw [← NNReal.coe_le_coe]
    exact h1 _ (sub x x.2)
  have hpl : w₀ (p : Algebra.adjoin ℤ (t : Set K)) < 1 := by
    rw [← NNReal.coe_lt_coe]
    show w.v ((p : Algebra.adjoin ℤ (t : Set K)) : K) < 1
    push_cast
    exact hp
  obtain ⟨ξ, η₀, hξ, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPointOfSeminorm V hAC hF1 _ w₀ hs hle hpl
  have hfr : ∀ x ∈ w.R, ∃ a ∈ Algebra.adjoin ℤ (t : Set K), ∃ b ∈ Algebra.adjoin ℤ (t : Set K),
      w.v b ≠ 0 ∧ x = a / b := by
    intro x _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hR.2.1 x
    rw [← ht] at ha hb
    obtain ⟨a0, ha0, m1, hm1, e1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_mul_mem_adjoin_int M ha
    obtain ⟨b0, hb0', m2, hm2, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_mul_mem_adjoin_int M hb
    have m1' : (m1 : K) ≠ 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm1).2.1
    have m2' : (m2 : K) ≠ 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm2).2.1
    refine ⟨a0 * m2, mul_mem ha0 (intCast_mem _ _), b0 * m1, mul_mem hb0' (intCast_mem _ _),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_ne_zero_of_point_eq_top w hw ?_, ?_⟩
    · rw [← e2]
      exact mul_ne_zero (mul_ne_zero hb0 m2') m1'
    · rw [← e1, ← e2]
      field_simp
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_untiltPoint_liesOver M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) ξ hξ w _ (fun a _ => top a) hfr η₀
    (fun r => by rw [hn]; rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound.UntiltPointOver
