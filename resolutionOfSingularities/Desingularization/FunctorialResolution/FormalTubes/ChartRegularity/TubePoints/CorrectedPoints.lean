import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.LiftedPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

section

variable {k : Type u} [Field k] {B A : Type u} [CommRing B] {_iB : Algebra k B} [CommRing A] {_iA : Algebra k A}
  {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) {N M₄ M : ℕ} {g : Fin E.codim → A} {J : Fin E.codim ↪ Fin E.numCoords}
  {κ : Type u} [Field κ]

abbrev correctedPoint (θ : E.ambientChartAt N M₄ M g J →+* E.completedChartPolynomials g J) (ηC : E.completedChartPolynomials g J →+* HahnRing κ) : A →+* HahnRing κ :=
  ηC.comp (θ.comp (algebraMap A (E.ambientChartAt N M₄ M g J)))

theorem eval_constantPolynomial (ηC : E.completedChartPolynomials g J →+* HahnRing κ) (η₁ : E.fittingChartAt g J →+* HahnRing κ)
    (hC : ∀ a, ηC (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.C a)) = η₁ a) (a : A) :
    ηC ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (E.constantMap g J) a) = η₁ (algebraMap B (E.fittingChartAt g J) (E.restriction a)) := by
  exact hC (algebraMap B (E.fittingChartAt g J) (E.restriction a))

theorem eval_parameterConstant (ηC : E.completedChartPolynomials g J →+* HahnRing κ) (η₁ : E.fittingChartAt g J →+* HahnRing κ)
    (hC : ∀ a, ηC (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.C a)) = η₁ a) :
    ηC (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J)) = η₁ (algebraMap B (E.fittingChartAt g J) F.parameter) := by
  exact (hC (algebraMap B (E.fittingChartAt g J) (E.restriction E.parameter))).trans
    (congrArg (fun x => η₁ (algebraMap B (E.fittingChartAt g J) x)) E.restriction_parameter)

variable {θ : E.ambientChartAt N M₄ M g J →+* E.completedChartPolynomials g J} (hθ : E.IsTaylorShift N M₄ M g J θ)
  {ηC : E.completedChartPolynomials g J →+* HahnRing κ} {η₁ : E.fittingChartAt g J →+* HahnRing κ}
  (hC : ∀ a, ηC (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.C a)) = η₁ a)
include hθ hC

theorem correctedPoint_parameter : correctedPoint E θ ηC E.parameter = η₁ (algebraMap B (E.fittingChartAt g J) F.parameter) := by
  have ht := hθ.2.1
  show ηC (θ (algebraMap A _ E.parameter)) = _
  rw [show θ (algebraMap A _ E.parameter) = _ from ht]
  exact eval_parameterConstant E ηC η₁ hC

theorem correctedPoint_coordinate_mem_range {e : Fin E.codim → HahnRing κ} (hX : ∀ l, ηC (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.X l)) = e l)
    (l : Fin E.codim) : correctedPoint E θ ηC (E.coord (J l)) =
    η₁ (algebraMap B (E.fittingChartAt g J) (E.restriction (E.coord (J l)))) + η₁ (algebraMap B (E.fittingChartAt g J) F.parameter) ^ M * e l := by
  have hj := hθ.2.2.1 l
  show ηC (θ (algebraMap A _ (E.coord (J l)))) = _
  rw [show θ (algebraMap A _ (E.coord (J l))) = _ from hj, map_add, map_mul, map_pow,
    eval_constantPolynomial E ηC η₁ hC, eval_parameterConstant E ηC η₁ hC, hX]

theorem correctedPoint_coordinate_of_not_mem_range (i : Fin E.numCoords) (hi : i ∉ Set.range J) : correctedPoint E θ ηC (E.coord i) =
    η₁ (algebraMap B (E.fittingChartAt g J) (E.restriction (E.coord i))) := by
  have hi' := hθ.2.2.2.1 i hi
  show ηC (θ (algebraMap A _ (E.coord i))) = _
  rw [show θ (algebraMap A _ (E.coord i)) = _ from hi']
  exact eval_constantPolynomial E ηC η₁ hC (E.coord i)

theorem exists_correctedPoint_eq_add_mul (a : A) : ∃ z, correctedPoint E θ ηC a =
    η₁ (algebraMap B (E.fittingChartAt g J) (E.restriction a)) + η₁ (algebraMap B (E.fittingChartAt g J) F.parameter) * z := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hθ.2.2.2.2 a)
  refine ⟨ηC c, ?_⟩
  have hsplit : θ (algebraMap A _ a) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (E.constantMap g J) a +
      c * algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) := by
    rw [hc]; exact (add_sub_cancel _ _).symm
  show ηC (θ (algebraMap A _ a)) = _
  rw [hsplit, map_add, map_mul, eval_constantPolynomial E ηC η₁ hC, eval_parameterConstant E ηC η₁ hC, mul_comm (ηC c)]

end

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints
