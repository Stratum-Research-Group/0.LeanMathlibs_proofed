import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.AdditivePolynomials.IntegralTaylorReduction
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def algebraMapOfValuationSubring : coeffValuationSubring U.K' →+* U.AA where
  toFun a := ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def framePoint (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

noncomputable def evalFrame (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : U.AA := eval₂ (algebraMapOfValuationSubring U) (framePoint U) G

lemma coe_evalFrame (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : ((evalFrame U G : U.AA) : P) = evalIntegral U.K' U.x G := by
  have key : (U.AA.subtype.comp (eval₂Hom (algebraMapOfValuationSubring U) (framePoint U)) : MvPolynomial (Fin U.M) (coeffValuationSubring U.K') →+* P) =
      eval₂Hom ((U.K'.subtype).comp (coeffValuationSubring U.K').subtype) U.x := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [algebraMapOfValuationSubring]
    · intro a; simp [framePoint]
  exact congrArg (fun f => f G) key

lemma ofAdjoinRange_algebraMapOfValuationSubring (a : coeffValuationSubring U.K') : U.jA (algebraMapOfValuationSubring U a) = U.jO (U.taylor (a : U.K')) := U.compat _

variable {U} (H : U.OO ≃+* U.OO) (Θ : Matrix (Fin U.M) (Fin U.M) (integralSubring U)) (cc : coeffValuationSubring U.K' → integralSubring U)

noncomputable def matrixRowLinearForm (a : Fin U.M) : MvPolynomial (Fin U.M) (integralSubring U) := ∑ l, C (Θ a l) * X l

noncomputable def substitutedPolynomial (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : MvPolynomial (Fin U.M) (integralSubring U) :=
  ∑ d ∈ G.support, C (cc (G.coeff d)) * ∏ i ∈ d.support, matrixRowLinearForm Θ i ^ d i

lemma eval₂_substitutedPolynomial (hΘ : ∀ a, H (U.jA (framePoint U a)) = ∑ l, U.jO (Θ a l) * U.jA (framePoint U l))
    (hcc : ∀ a, U.jO (cc a) = H (U.jO (U.taylor (a : U.K')))) (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) (substitutedPolynomial Θ cc G) = H (U.jA (evalFrame U G)) := by
  conv_rhs => rw [evalFrame, eval₂_eq, map_sum, map_sum]
  rw [substitutedPolynomial, eval₂_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval₂_mul, eval₂_C, map_mul, map_mul, ofAdjoinRange_algebraMapOfValuationSubring, ← hcc, map_prod, map_prod, eval₂_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval₂_pow, map_pow, map_pow, hΘ, matrixRowLinearForm, eval₂_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X]; rfl

variable {E : Type u} [Field E] {red : U.O → E} (hred : IsReductionHomOnIntegral U red) (φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)

lemma map_reductionHom_eq_linearSubst_of_residue (hcc : ∀ a, red (cc a) = φ₂ (IsLocalRing.residue _ a)) (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    map (reductionHom hred) (substitutedPolynomial Θ cc G) =
      linearSubst (Matrix.of fun a l => red (Θ a l)) (map φ₂ (reduceCoeffs U.K' G)) := by
  rw [linearSubst, reduceCoeffs, map_map, aeval_def, eval₂_map, eval₂_eq, substitutedPolynomial, (MvPolynomial.map (reductionHom hred)).map_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_C, map_prod, RingHom.comp_apply, RingHom.comp_apply, reductionHom_apply, hcc,
    MvPolynomial.algebraMap_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, matrixRowLinearForm, (MvPolynomial.map (reductionHom hred)).map_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_C, map_X, reductionHom_apply, Matrix.of_apply]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
