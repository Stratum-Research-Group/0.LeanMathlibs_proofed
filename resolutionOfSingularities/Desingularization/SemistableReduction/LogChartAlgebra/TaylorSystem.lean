import Desingularization.SemistableReduction.LogChartAlgebra.MaximalIdealMonomialSpan
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K) [IsLocalRing Q.R]

noncomputable def taylorSystem : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData k Q.R Q.TaylorVars where
  D := Q.hasseOperator
  D_zero := Q.hasseOperator_zero
  leib := Q.hasseOperator_mul
  isY := Q.isParameterVar
  isW := Q.isResidueVar
  Valid := Q.IsMonomialExponent
  mon := Q.monomial
  valid_add _ _ hp hq := Q.isMonomialExponent_add hp hq
  mon_add _ _ hp hq := Q.monomial_add hp hq
  valid_zero := Q.isMonomialExponent_zero
  mon_zero := Q.monomial_zero
  valid_single := Q.isMonomialExponent_single
  delta _ N hp := Q.monomial_mul_hasseOperator_monomial hp N
  coeff_eq_zero_of_exists_isW _ N hp hN := Q.scalar_eq_zero_of_exists_isResidueVar hp N hN
  ylead := Q.yExponent
  ylead_spec _ hp := Q.yExponent_spec hp
  m_span := Q.maximalIdeal_eq_span_monomial
  gens := Q.exists_finset_closure_eq_isMonomialExponent

end TaylorChartData

def TaylorApproximationProperty (k : Type u) [Field k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (Q : TaylorChartData k K) [IsLocalRing Q.R], Q.taylorSystem.ExistsApproxConstantLift

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
