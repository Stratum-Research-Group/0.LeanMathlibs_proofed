import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def supportToExtension (w : LocalSeminorm k K) : w.R →+* K' := (algebraMap K K').comp w.R.val.toRingHom

theorem supportToExtension_apply (w : LocalSeminorm k K) (a : w.R) : (supportToExtension w a : K') = algebraMap K K' (a : K) := rfl

noncomputable def evalAt (w : LocalSeminorm k K) (T : K') (P : (w.R)[X]) : K' := P.eval₂ (supportToExtension w) T

theorem evalAt_mul (w : LocalSeminorm k K) (T : K') (P Q : (w.R)[X]) : evalAt w T (P * Q) = evalAt w T P * evalAt w T Q :=
  eval₂_mul _ _

theorem evalAt_add (w : LocalSeminorm k K) (T : K') (P Q : (w.R)[X]) : evalAt w T (P + Q) = evalAt w T P + evalAt w T Q :=
  eval₂_add _ _

theorem evalAt_one (w : LocalSeminorm k K) (T : K') : evalAt w T 1 = 1 := eval₂_one _ _

theorem evalAt_C (w : LocalSeminorm k K) (T : K') (a : w.R) : evalAt w T (C a) = algebraMap K K' (a : K) :=
  eval₂_C _ _

theorem evalAt_X (w : LocalSeminorm k K) (T : K') : evalAt w T X = T := eval₂_X _ _

theorem evalAt_eq_aeval (w : LocalSeminorm k K) (T : K') (P : (w.R)[X]) :
    evalAt w T P = aeval T (P.map w.R.val.toRingHom) := by
  unfold evalAt
  rw [aeval_def, eval₂_map]
  rfl

theorem eq_zero_of_evalAt_eq_zero (w : LocalSeminorm k K) {T : K'} (hT : Transcendental K T) {P : (w.R)[X]} (h : evalAt w T P = 0) :
    P = 0 := by
  by_contra hP
  apply hT
  refine ⟨P.map w.R.val.toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (f := w.R.val.toRingHom) Subtype.val_injective).2 hP
  · rw [← evalAt_eq_aeval]
    exact h

theorem evalAt_ne_zero_of_gaussNorm_ne_zero (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {Q : (w.R)[X]}
    (hQ : gaussNorm w t Q ≠ 0) : evalAt w T Q ≠ 0 := by
  intro h
  apply hQ
  rw [eq_zero_of_evalAt_eq_zero w hT h]
  exact (gaussNorm_eq_zero_iff w ht 0).2 (fun i => by simp [RadiusTorsor.toFun_zero])

def gaussPointSupport (w : LocalSeminorm k K) (t : ℝ) (ht : 0 < t) (T : K') (hT : Transcendental K T) : Subalgebra k K' where
  carrier := {x | ∃ P Q : (w.R)[X], gaussNorm w t Q ≠ 0 ∧ x = evalAt w T P / evalAt w T Q}
  mul_mem' := by
    rintro a b ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
    · rw [gaussNorm_mul w ht]
      exact mul_ne_zero h₁ h₂
    · rw [evalAt_mul, evalAt_mul, div_mul_div_comm]
  add_mem' := by
    rintro a b ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
    · rw [gaussNorm_mul w ht]
      exact mul_ne_zero h₁ h₂
    · rw [evalAt_add, evalAt_mul, evalAt_mul, evalAt_mul, div_add_div _ _ (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT h₁) (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT h₂)]
  algebraMap_mem' := fun c => by
    refine ⟨C (algebraMap k w.R c), 1, ?_, ?_⟩
    · rw [gaussNorm_one]
      exact one_ne_zero
    · rw [evalAt_C, evalAt_one, div_one]
      simp [IsScalarTower.algebraMap_apply k K K']

theorem gaussNorm_div_eq_of_evalAt_div_eq (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T)
    {P₁ Q₁ P₂ Q₂ : (w.R)[X]}
    (h₁ : gaussNorm w t Q₁ ≠ 0) (h₂ : gaussNorm w t Q₂ ≠ 0) (h : evalAt w T P₁ / evalAt w T Q₁ = evalAt w T P₂ / evalAt w T Q₂) :
    gaussNorm w t P₁ / gaussNorm w t Q₁ = gaussNorm w t P₂ / gaussNorm w t Q₂ := by
  rw [div_eq_div_iff (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT h₁) (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT h₂)] at h
  have h' : P₁ * Q₂ = P₂ * Q₁ := by
    have hz : evalAt w T (P₁ * Q₂ - P₂ * Q₁) = 0 := by
      rw [evalAt_eq_aeval, Polynomial.map_sub, map_sub, ← evalAt_eq_aeval, ← evalAt_eq_aeval, evalAt_mul, evalAt_mul, h,
        sub_self]
    exact sub_eq_zero.1 (eq_zero_of_evalAt_eq_zero w hT hz)
  rw [div_eq_div_iff h₁ h₂, ← gaussNorm_mul w ht, ← gaussNorm_mul w ht, h']

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
