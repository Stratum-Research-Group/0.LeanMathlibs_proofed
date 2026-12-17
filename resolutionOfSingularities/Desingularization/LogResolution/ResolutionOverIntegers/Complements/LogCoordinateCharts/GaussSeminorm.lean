import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

section
variable (w : LocalSeminorm k K) (T : K')

noncomputable def valuationRingToField : w.R →+* K' := (algebraMap K K').comp (algebraMap w.R K)

noncomputable def evalAtT : (w.R)[X] →+* K' := eval₂RingHom (valuationRingToField w) T

variable {w T}

theorem eval_eq_aeval (P : (w.R)[X]) : evalAtT w T P = aeval T (P.map (algebraMap w.R K)) := by
  rw [aeval_def, eval₂_map]; rfl

theorem eval_injective (hT : Transcendental K T) : Function.Injective (evalAtT w T) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  rw [eval_eq_aeval] at hP
  have h := (transcendental_iff_injective.1 hT)
  have h0 : P.map (algebraMap w.R K) = 0 := h (hP.trans (map_zero _).symm)
  exact (Polynomial.map_injective _ Subtype.val_injective) (h0.trans (Polynomial.map_zero _).symm)

theorem eval_C (a : w.R) : evalAtT w T (C a) = algebraMap K K' (a : K) := by
  simp [evalAtT, valuationRingToField]

theorem eval_X : evalAtT w T X = T := by simp [evalAtT]

variable [IsLocalRing w.R] {ρ : ℝ}

theorem ne_zero_of_gaussNorm_ne_zero {Q : (w.R)[X]} (hQ : gaussNormResidue w ρ Q ≠ 0) : Q ≠ 0 := by
  rintro rfl; apply hQ; simp [gaussNormResidue]

theorem eval_ne_zero_of_gaussNorm_ne_zero (hT : Transcendental K T) {Q : (w.R)[X]} (hQ : gaussNormResidue w ρ Q ≠ 0) : evalAtT w T Q ≠ 0 := by
  intro h; exact ne_zero_of_gaussNorm_ne_zero hQ ((eval_injective hT) (h.trans (map_zero _).symm))

variable (w T)

noncomputable def gaussPointRing (hT : Transcendental K T) (hρ : 0 < ρ) : Subalgebra k K' where
  carrier := {x | ∃ P Q : (w.R)[X], gaussNormResidue w ρ Q ≠ 0 ∧ x = evalAtT w T P / evalAtT w T Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * P', Q * Q', by rw [gaussNorm_mul hρ]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + P' * Q, Q * Q', by rw [gaussNorm_mul hρ]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (eval_ne_zero_of_gaussNorm_ne_zero hT hQ) (eval_ne_zero_of_gaussNorm_ne_zero hT hQ')]
    simp only [map_add, map_mul]; ring
  algebraMap_mem' c := by
    refine ⟨C (algebraMap k w.R c), 1, by rw [gaussNorm_one]; exact one_ne_zero, ?_⟩
    rw [map_one, div_one, eval_C]
    simp [IsScalarTower.algebraMap_apply k K K']

open Classical in
noncomputable def gaussSeminorm (hT : Transcendental K T) (hρ : 0 < ρ) (x : K') : ℝ :=
  if h : x ∈ gaussPointRing w T hT hρ then gaussNormResidue w ρ h.choose / gaussNormResidue w ρ h.choose_spec.choose else 0

variable {w T}

theorem gaussSeminorm_eq_div {hT : Transcendental K T} {hρ : 0 < ρ} {x : K'} {P Q : (w.R)[X]} (hQ : gaussNormResidue w ρ Q ≠ 0)
    (hx : x = evalAtT w T P / evalAtT w T Q) : gaussSeminorm w T hT hρ x = gaussNormResidue w ρ P / gaussNormResidue w ρ Q := by
  have h : x ∈ gaussPointRing w T hT hρ := ⟨P, Q, hQ, hx⟩
  unfold gaussSeminorm
  rw [dif_pos h]
  obtain ⟨hQ0, hx0⟩ := h.choose_spec.choose_spec
  set P0 := h.choose
  set Q0 := h.choose_spec.choose
  have he : evalAtT w T P0 / evalAtT w T Q0 = evalAtT w T P / evalAtT w T Q := hx0.symm.trans hx
  rw [div_eq_div_iff (eval_ne_zero_of_gaussNorm_ne_zero hT hQ0) (eval_ne_zero_of_gaussNorm_ne_zero hT hQ), ← map_mul, ← map_mul] at he
  have hp := congrArg (gaussNormResidue w ρ) (eval_injective hT he)
  rw [gaussNorm_mul hρ, gaussNorm_mul hρ] at hp
  rw [div_eq_div_iff hQ0 hQ]; exact hp

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
