import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.FractionNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartAsLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartComap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.RegularLocalRingComap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WeightedHomogeneousSubmodule
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u

namespace FractionNormProducts

section
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem isLocalization_of_forall_mul_eq (R' : Subalgebra kb K) {A : Type u} [CommRing A] (e : A →+* R') (hinj : Function.Injective e)
    (hsurj : ∀ x : R', ∃ a s, IsUnit (e s) ∧ x * e s = e a) :
    @IsLocalization A _ ((IsUnit.submonoid R').comap e) R' _ e.toAlgebra := by
  let _ := e.toAlgebra
  rw [isLocalization_iff]
  refine ⟨fun y => y.2, fun x => ?_, fun hxy => ⟨1, by rw [hinj hxy]⟩⟩
  obtain ⟨a, s, hs, h⟩ := hsurj x
  exact ⟨(a, ⟨s, hs⟩), h⟩

theorem isUnit_iff_isUnitIn {R' : Subalgebra kb K} (x : R') : IsUnit x ↔ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R' (x : K) := by
  constructor
  · rintro ⟨u, rfl⟩
    have e := congrArg (fun y : R' => (y : K)) u.mul_inv
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at e
    refine ⟨u.1.2, fun h0 => ?_, ?_⟩
    · rw [h0, zero_mul] at e
      exact zero_ne_one e
    · rw [← eq_inv_of_mul_eq_one_right e]
      exact (u⁻¹ : R'ˣ).1.2
  · rintro ⟨-, h0, hinv⟩
    refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : R')) (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    exact mul_inv_cancel₀ h0

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem fractionNorm_sub_le_max (x y : FractionRing O) : fractionNorm Vp (x - y) ≤ max (fractionNorm Vp x) (fractionNorm Vp y) := by
  rw [sub_eq_add_neg, ← TiltPointSeminorm.fractionNorm_neg (Vp := Vp) y]
  exact NormFunctionTransfer.fractionNorm_add_le_max Vp _ _

theorem fractionNorm_sub_le_of_mul_eq {X Y u u' a a' : FractionRing O} (hX : X * u = a) (hY : Y * u' = a') (hu : fractionNorm Vp u = 1)
    (hu' : fractionNorm Vp u' = 1) {c : NNReal} (ha : fractionNorm Vp (a - a') ≤ c) (huu : fractionNorm Vp (u - u') ≤ c)
    (ha' : fractionNorm Vp a' ≤ 1) : fractionNorm Vp (X - Y) ≤ c := by
  have e : (X - Y) * (u * u') = (a - a') * u' - a' * (u - u') := by rw [← hX, ← hY]; ring
  have h2 : fractionNorm Vp ((X - Y) * (u * u')) = fractionNorm Vp (X - Y) := by
    rw [NormFunctionTransfer.fractionNorm_mul, NormFunctionTransfer.fractionNorm_mul, hu, hu', mul_one, mul_one]
  rw [← h2, e]
  refine (fractionNorm_sub_le_max _ _).trans (max_le ?_ ?_)
  · rw [NormFunctionTransfer.fractionNorm_mul, hu', mul_one]; exact ha
  · rw [NormFunctionTransfer.fractionNorm_mul]
    exact (mul_le_of_le_one_left bot_le ha').trans huu

variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

noncomputable def evalToSubalgebra (ib : Kb →ₐ[kb] K) (β : Fin N → K) (R' : Subalgebra kb K)
    (hle : WeightedProductChart.adjoinVars ib β (R'.comap ib) ≤ R') : MvPolynomial (Fin N) (R'.comap ib) →+* R' :=
  (WeightedProductChart.evalOfSubalgebraCoeffs ib β (R'.comap ib)).codRestrict R' (fun Q => hle ((WeightedProductChart.mem_adjoinVars ib β _ _).2 ⟨Q, rfl⟩))

theorem coe_evalSubalgebra (ib : Kb →ₐ[kb] K) (β : Fin N → K) (R' : Subalgebra kb K)
    (hle : WeightedProductChart.adjoinVars ib β (R'.comap ib) ≤ R') (Q : MvPolynomial (Fin N) (R'.comap ib)) :
    (evalToSubalgebra ib β R' hle Q : K) = WeightedProductChart.evalOfSubalgebraCoeffs ib β (R'.comap ib) Q := rfl

theorem evalSubalgebra_C (ib : Kb →ₐ[kb] K) (β : Fin N → K) (R' : Subalgebra kb K)
    (hle : WeightedProductChart.adjoinVars ib β (R'.comap ib) ≤ R') (r : R'.comap ib) :
    evalToSubalgebra ib β R' hle (MvPolynomial.C r) = comapInclusion ib R' r :=
  Subtype.ext (by rw [coe_evalSubalgebra, WeightedProductChart.evalOfSubalgebraCoeffs_C, coe_comapHom])

theorem evalSubalgebra_X (ib : Kb →ₐ[kb] K) (β : Fin N → K) (R' : Subalgebra kb K)
    (hle : WeightedProductChart.adjoinVars ib β (R'.comap ib) ≤ R') (i : Fin N) :
    (evalToSubalgebra ib β R' hle (MvPolynomial.X i) : K) = β i := by
  rw [coe_evalSubalgebra, WeightedProductChart.evalOfSubalgebraCoeffs_X]

end

end FractionNormProducts

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
