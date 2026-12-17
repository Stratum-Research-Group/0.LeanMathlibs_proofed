import Desingularization.SemistableReduction.PolydiscInvariance.ChartExtensionProperties
open scoped BigOperators
open IntermediateField
namespace Desingularization.SemistableReduction.CubeTranslations.VarsFactorThroughRatFunc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def toFieldRange (i : K →ₐ[k] K') : K →+* i.fieldRange where
  toFun x := ⟨i x, x, rfl⟩
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

noncomputable def evalAlgHom (i : K →ₐ[k] K') (u : K') : Polynomial K →ₐ[k] K' :=
  { Polynomial.eval₂RingHom (i : K →+* K') u with
    commutes' := fun r => by
      show Polynomial.eval₂ (i : K →+* K') u (algebraMap k (Polynomial K) r) = algebraMap k K' r
      rw [Polynomial.algebraMap_apply, Polynomial.eval₂_C]
      exact i.commutes r }

theorem evalAlgHom_apply (i : K →ₐ[k] K') (u : K') (p : Polynomial K) :
    evalAlgHom i u p = Polynomial.eval₂ (i : K →+* K') u p := rfl

theorem evalAlgHom_injective (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) :
    Function.Injective (evalAlgHom i u) := by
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

noncomputable def liftRatFunc (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) : RatFunc K →ₐ[k] K' :=
  RatFunc.liftAlgHom (evalAlgHom i u) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (evalAlgHom_injective i u hu))

theorem liftRatFunc_algebraMap_polynomial (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) (p : Polynomial K) :
    liftRatFunc i u hu (algebraMap (Polynomial K) (RatFunc K) p) = evalAlgHom i u p := by
  have h := RatFunc.liftAlgHom_apply_div (evalAlgHom i u)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (evalAlgHom_injective i u hu)) p 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

theorem liftRatFunc_algebraMap (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) (f : K) :
    liftRatFunc i u hu (algebraMap K (RatFunc K) f) = i f := by
  have e : algebraMap K (RatFunc K) f = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C f) := by
    rw [RatFunc.algebraMap_C]; rfl
  rw [e, liftRatFunc_algebraMap_polynomial, evalAlgHom_apply, Polynomial.eval₂_C]
  rfl

theorem liftRatFunc_X (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) :
    liftRatFunc i u hu RatFunc.X = u := by
  rw [← RatFunc.algebraMap_X, liftRatFunc_algebraMap_polynomial, evalAlgHom_apply, Polynomial.eval₂_X]

theorem liftRatFunc_mem (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) (L : Subfield K')
    (hi : ∀ f, i f ∈ L) (huL : u ∈ L) (g : RatFunc K) : liftRatFunc i u hu g ∈ L := by
  have hP : ∀ p : Polynomial K, liftRatFunc i u hu (algebraMap (Polynomial K) (RatFunc K) p) ∈ L := by
    intro p
    rw [liftRatFunc_algebraMap_polynomial, evalAlgHom_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add]; exact L.add_mem hp hq
    | monomial n c =>
      rw [Polynomial.eval₂_monomial]
      exact L.mul_mem (hi c) (L.pow_mem huL n)
  induction g using RatFunc.induction_on with
  | f p q _ => rw [map_div₀]; exact L.div_mem (hP p) (hP q)

end Desingularization.SemistableReduction.CubeTranslations.VarsFactorThroughRatFunc
