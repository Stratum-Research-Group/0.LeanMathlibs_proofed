import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralTaylorExpansion
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

noncomputable def algebraInclusion : valuationField U.K' →+* U.AA where
  toFun a := ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def coordinates (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

noncomputable def evalAlgebra (G : MvPolynomial (Fin U.M) (valuationField U.K')) : U.AA := eval₂ (algebraInclusion U) (coordinates U) G

lemma evaluation_coe (G : MvPolynomial (Fin U.M) (valuationField U.K')) : ((evalAlgebra U G : U.AA) : P) = evalIntegral U.K' U.x G := by
  have key : (U.AA.subtype.comp (eval₂Hom (algebraInclusion U) (coordinates U)) : MvPolynomial (Fin U.M) (valuationField U.K') →+* P) =
      eval₂Hom ((U.K'.subtype).comp (valuationField U.K').subtype) U.x := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [algebraInclusion]
    · intro a; simp [coordinates]
  exact congrArg (fun f => f G) key

lemma algebraInclusion_comp_inclusion (a : valuationField U.K') : U.jA (algebraInclusion U a) = U.jO (U.taylorExpansion (a : U.K')) := U.compat _

variable {U} (H : U.OO ≃+* U.OO) (Θ : Matrix (Fin U.M) (Fin U.M) (integralSubring U)) (cc : valuationField U.K' → integralSubring U)

noncomputable def seriesValuation (a : Fin U.M) : MvPolynomial (Fin U.M) (integralSubring U) := ∑ l, C (Θ a l) * X l

noncomputable def twistedSeries (G : MvPolynomial (Fin U.M) (valuationField U.K')) : MvPolynomial (Fin U.M) (integralSubring U) :=
  ∑ d ∈ G.support, C (cc (G.coeff d)) * ∏ i ∈ d.support, seriesValuation Θ i ^ d i

lemma secondDerivative_eval (hΘ : ∀ a, H (U.jA (coordinates U a)) = ∑ l, U.jO (Θ a l) * U.jA (coordinates U l))
    (hcc : ∀ a, U.jO (cc a) = H (U.jO (U.taylorExpansion (a : U.K')))) (G : MvPolynomial (Fin U.M) (valuationField U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (coordinates U a)) (twistedSeries Θ cc G) = H (U.jA (evalAlgebra U G)) := by
  conv_rhs => rw [evalAlgebra, eval₂_eq, map_sum, map_sum]
  rw [twistedSeries, eval₂_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval₂_mul, eval₂_C, map_mul, map_mul, algebraInclusion_comp_inclusion, ← hcc, map_prod, map_prod, eval₂_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval₂_pow, map_pow, map_pow, hΘ, seriesValuation, eval₂_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X]; rfl

variable {E : Type u} [Field E] {red : U.O → E} (hred : HasGoodReduction U red) (φ₂ : residue U.K' →+* E)

lemma secondDerivative_reduction (hcc : ∀ a, red (cc a) = φ₂ (IsLocalRing.residue _ a)) (G : MvPolynomial (Fin U.M) (valuationField U.K')) :
    map (reduceIntegralSubring hred) (twistedSeries Θ cc G) =
      substitution (Matrix.of fun a l => red (Θ a l)) (map φ₂ (reduceIntegral U.K' G)) := by
  rw [substitution, reduceIntegral, map_map, aeval_def, eval₂_map, eval₂_eq, twistedSeries, RingHom.map_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_C, map_prod, RingHom.comp_apply, RingHom.comp_apply, integralReduction_apply, hcc,
    MvPolynomial.algebraMap_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, seriesValuation, RingHom.map_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_C, map_X, integralReduction_apply, Matrix.of_apply]
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
