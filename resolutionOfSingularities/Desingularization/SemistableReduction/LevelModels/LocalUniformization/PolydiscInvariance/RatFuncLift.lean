import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ValuationCentersAndLocalizations
open scoped BigOperators
open IntermediateField
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def toFieldRange (i : K →ₐ[k] K') : K →+* i.fieldRange where
  toFun x := ⟨i x, x, rfl⟩
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

noncomputable def eval₂AlgHom (i : K →ₐ[k] K') (u : K') : Polynomial K →ₐ[k] K' :=
  { Polynomial.eval₂RingHom (i : K →+* K') u with
    commutes' := fun r => by
      show Polynomial.eval₂ (i : K →+* K') u (algebraMap k (Polynomial K) r) = algebraMap k K' r
      rw [Polynomial.algebraMap_apply, Polynomial.eval₂_C]
      exact i.commutes r }

theorem eval₂AlgHom_apply (i : K →ₐ[k] K') (u : K') (p : Polynomial K) :
    eval₂AlgHom i u p = Polynomial.eval₂ (i : K →+* K') u p := rfl

theorem eval₂AlgHom_injective (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) :
    Function.Injective (eval₂AlgHom i u) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  apply hu
  refine ⟨p.map (toFieldRange i), ?_, ?_⟩
  · intro h0
    apply hne
    exact Polynomial.map_injective (toFieldRange i) (toFieldRange i).injective
      (by rw [h0, Polynomial.map_zero])
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp

noncomputable def ratFuncLift (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) : RatFunc K →ₐ[k] K' :=
  RatFunc.liftAlgHom (eval₂AlgHom i u) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval₂AlgHom_injective i u hu))

theorem ratFuncLift_algebraMap_polynomial (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) (p : Polynomial K) :
    ratFuncLift i u hu (algebraMap (Polynomial K) (RatFunc K) p) = eval₂AlgHom i u p := by
  have h := RatFunc.liftAlgHom_apply_div (eval₂AlgHom i u)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval₂AlgHom_injective i u hu)) p 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

theorem ratFuncLift_algebraMap (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) (f : K) :
    ratFuncLift i u hu (algebraMap K (RatFunc K) f) = i f := by
  have e : algebraMap K (RatFunc K) f = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C f) := by
    rw [RatFunc.algebraMap_C]; rfl
  rw [e, ratFuncLift_algebraMap_polynomial, eval₂AlgHom_apply, Polynomial.eval₂_C]
  rfl

theorem ratFuncLift_X (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) :
    ratFuncLift i u hu RatFunc.X = u := by
  rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap_polynomial, eval₂AlgHom_apply, Polynomial.eval₂_X]

theorem ratFuncLift_mem (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) (L : Subfield K')
    (hi : ∀ f, i f ∈ L) (huL : u ∈ L) (g : RatFunc K) : ratFuncLift i u hu g ∈ L := by
  have hP : ∀ p : Polynomial K, ratFuncLift i u hu (algebraMap (Polynomial K) (RatFunc K) p) ∈ L := by
    intro p
    rw [ratFuncLift_algebraMap_polynomial, eval₂AlgHom_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add]; exact L.add_mem hp hq
    | monomial n c =>
      rw [Polynomial.eval₂_monomial]
      exact L.mul_mem (hi c) (L.pow_mem huL n)
  induction g using RatFunc.induction_on with
  | f p q _ => rw [map_div₀]; exact L.div_mem (hP p) (hP q)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
