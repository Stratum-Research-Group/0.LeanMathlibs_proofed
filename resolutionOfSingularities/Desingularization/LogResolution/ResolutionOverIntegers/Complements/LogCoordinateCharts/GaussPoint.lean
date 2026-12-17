import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

section
variable {w : LocalSeminorm k K} {T : K'} [IsLocalRing w.R] {ρ : ℝ} {hT : Transcendental K T} {hρ : 0 < ρ}

theorem gaussNormResidue_one_ne_zero : gaussNormResidue w ρ 1 ≠ 0 := by rw [gaussNorm_one]; exact one_ne_zero

theorem evalAtT_mem_gaussPointRing (P : (w.R)[X]) : evalAtT w T P ∈ gaussPointRing w T hT hρ := ⟨P, 1, gaussNormResidue_one_ne_zero, by simp⟩

theorem gaussSeminorm_evalAtT (P : (w.R)[X]) : gaussSeminorm w T hT hρ (evalAtT w T P) = gaussNormResidue w ρ P := by
  rw [gaussSeminorm_eq_div (P := P) (Q := 1) gaussNormResidue_one_ne_zero (by rw [map_one, div_one]), gaussNorm_one, div_one]

theorem gaussSeminorm_one : gaussSeminorm w T hT hρ 1 = 1 := by
  have h := gaussSeminorm_evalAtT (hT := hT) (hρ := hρ) (w := w) (T := T) 1
  rw [map_one, gaussNorm_one] at h
  exact h

theorem gaussSeminorm_nonneg (x : K') : 0 ≤ gaussSeminorm w T hT hρ x := by
  unfold gaussSeminorm
  split_ifs
  · exact div_nonneg (gaussNorm_nonneg hρ _) (gaussNorm_nonneg hρ _)
  · exact le_rfl

theorem gaussNormResidue_pos (hρ : 0 < ρ) {Q : (w.R)[X]} (hQ : gaussNormResidue w ρ Q ≠ 0) : 0 < gaussNormResidue w ρ Q :=
  lt_of_le_of_ne (gaussNorm_nonneg hρ Q) (Ne.symm hQ)

theorem gaussSeminorm_mul {x y : K'} (hx : x ∈ gaussPointRing w T hT hρ) (hy : y ∈ gaussPointRing w T hT hρ) :
    gaussSeminorm w T hT hρ (x * y) = gaussSeminorm w T hT hρ x * gaussSeminorm w T hT hρ y := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨P', Q', hQ', rfl⟩ := hy
  rw [gaussSeminorm_eq_div hQ rfl, gaussSeminorm_eq_div hQ' rfl, gaussSeminorm_eq_div (P := P * P') (Q := Q * Q')
    (by rw [gaussNorm_mul hρ]; exact mul_ne_zero hQ hQ') (by rw [map_mul, map_mul, div_mul_div_comm]),
    gaussNorm_mul hρ, gaussNorm_mul hρ, mul_div_mul_comm]

theorem gaussSeminorm_add_le_max {x y : K'} (hx : x ∈ gaussPointRing w T hT hρ) (hy : y ∈ gaussPointRing w T hT hρ) :
    gaussSeminorm w T hT hρ (x + y) ≤ max (gaussSeminorm w T hT hρ x) (gaussSeminorm w T hT hρ y) := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨P', Q', hQ', rfl⟩ := hy
  have hQQ : gaussNormResidue w ρ (Q * Q') ≠ 0 := by rw [gaussNorm_mul hρ]; exact mul_ne_zero hQ hQ'
  rw [gaussSeminorm_eq_div hQ rfl, gaussSeminorm_eq_div hQ' rfl, gaussSeminorm_eq_div (P := P * Q' + P' * Q) (Q := Q * Q') hQQ
    (by rw [div_add_div _ _ (eval_ne_zero_of_gaussNorm_ne_zero hT hQ) (eval_ne_zero_of_gaussNorm_ne_zero hT hQ')]; simp only [map_add, map_mul]; ring)]
  have hpos : 0 < gaussNormResidue w ρ Q * gaussNormResidue w ρ Q' := mul_pos (gaussNormResidue_pos hρ hQ) (gaussNormResidue_pos hρ hQ')
  rw [gaussNorm_mul hρ Q Q']
  calc gaussNormResidue w ρ (P * Q' + P' * Q) / (gaussNormResidue w ρ Q * gaussNormResidue w ρ Q')
      ≤ max (gaussNormResidue w ρ (P * Q')) (gaussNormResidue w ρ (P' * Q)) / (gaussNormResidue w ρ Q * gaussNormResidue w ρ Q') :=
        div_le_div_of_nonneg_right (gaussNorm_add_le hρ _ _) hpos.le
    _ = max (gaussNormResidue w ρ P / gaussNormResidue w ρ Q) (gaussNormResidue w ρ P' / gaussNormResidue w ρ Q') := by
        rw [← max_div_div_right hpos.le, gaussNorm_mul hρ, gaussNorm_mul hρ, mul_div_mul_right _ _ hQ',
          mul_comm (gaussNormResidue w ρ P') (gaussNormResidue w ρ Q), mul_div_mul_left _ _ hQ]

theorem gaussSeminorm_eq_zero_iff_not_isUnitIn {x : K'} (hx : x ∈ gaussPointRing w T hT hρ) : gaussSeminorm w T hT hρ x = 0 ↔ ¬ IsUnitIn (gaussPointRing w T hT hρ) x := by
  constructor
  · rintro h0 ⟨-, hx0, hinv⟩
    have h := gaussSeminorm_mul hx hinv
    rw [mul_inv_cancel₀ hx0, h0, zero_mul, gaussSeminorm_one] at h
    exact one_ne_zero h
  · intro hnu
    by_contra h0
    apply hnu
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    rw [gaussSeminorm_eq_div hQ rfl] at h0
    have hP : gaussNormResidue w ρ P ≠ 0 := fun h => h0 (by rw [h, zero_div])
    exact ⟨⟨P, Q, hQ, rfl⟩, div_ne_zero (eval_ne_zero_of_gaussNorm_ne_zero hT hP) (eval_ne_zero_of_gaussNorm_ne_zero hT hQ), ⟨Q, P, hP, by rw [inv_div]⟩⟩

theorem algebraMap_eq_evalAtT_C (c : k) : algebraMap k K' c = evalAtT w T (C (algebraMap k w.R c)) := by
  rw [eval_C]
  simp [IsScalarTower.algebraMap_apply k K K']

variable (w T hT hρ)

noncomputable def gaussPoint : LocalSeminorm k K' where
  R := gaussPointRing w T hT hρ
  v := gaussSeminorm w T hT hρ
  junk x hx := by unfold gaussSeminorm; rw [dif_neg hx]
  nonneg := gaussSeminorm_nonneg
  one := gaussSeminorm_one
  mul x hx y hy := gaussSeminorm_mul hx hy
  add x hx y hy := gaussSeminorm_add_le_max hx hy
  triv c := by
    rw [algebraMap_eq_evalAtT_C (w := w) (T := T), gaussSeminorm_evalAtT, gaussNorm_C]
    have h := w.triv c
    simpa using h
  supp x hx := gaussSeminorm_eq_zero_iff_not_isUnitIn hx

variable {w T hT hρ}

theorem algebraMap_mem_gaussPointRing_iff (a : K) : algebraMap K K' a ∈ gaussPointRing w T hT hρ ↔ a ∈ w.R := by
  constructor
  · rintro ⟨P, Q, hQ, he⟩
    rw [eq_div_iff (eval_ne_zero_of_gaussNorm_ne_zero hT hQ), eval_eq_aeval, eval_eq_aeval] at he
    have he' : aeval T (C a * Q.map (algebraMap w.R K)) = aeval T (P.map (algebraMap w.R K)) := by
      rw [map_mul, aeval_C]; exact he
    have h := (transcendental_iff_injective.1 hT) he'
    obtain ⟨i, hi⟩ := exists_toFun_coeff_ne_zero_of_gaussNorm_ne_zero hρ hQ
    have hc := congrArg (fun p => Polynomial.coeff p i) h
    simp only [coeff_C_mul, coeff_map] at hc
    have hU : IsUnitIn w.R (Q.coeff i : K) := by
      by_contra hnu
      exact hi ((w.supp _ (Q.coeff i).2).2 hnu)
    obtain ⟨-, hq0, hqinv⟩ := hU
    have : a = (P.coeff i : K) * (Q.coeff i : K)⁻¹ := by
      have hc' : a * (Q.coeff i : K) = (P.coeff i : K) := hc
      rw [← hc']
      field_simp
    rw [this]
    exact mul_mem (P.coeff i).2 hqinv
  · intro ha
    have := evalAtT_mem_gaussPointRing (w := w) (T := T) (hT := hT) (hρ := hρ) (C ⟨a, ha⟩)
    rwa [eval_C] at this

theorem gaussPoint_restrictsTo : (gaussPoint w T hT hρ).RestrictsTo w := by
  refine ⟨?_, fun f => ?_⟩
  · ext a
    exact (algebraMap_mem_gaussPointRing_iff (hT := hT) (hρ := hρ) a).symm
  · by_cases hf : f ∈ w.R
    · show w.v f = gaussSeminorm w T hT hρ (algebraMap K K' f)
      have := gaussSeminorm_evalAtT (w := w) (T := T) (hT := hT) (hρ := hρ) (C ⟨f, hf⟩)
      rw [eval_C, gaussNorm_C] at this
      exact this.symm
    · rw [w.junk f hf]
      show 0 = gaussSeminorm w T hT hρ (algebraMap K K' f)
      unfold gaussSeminorm
      rw [dif_neg (fun h => hf ((algebraMap_mem_gaussPointRing_iff (hT := hT) (hρ := hρ) f).1 h))]

theorem gaussPoint_apply_T : (gaussPoint w T hT hρ).v T = ρ := by
  show gaussSeminorm w T hT hρ T = ρ
  have h := gaussSeminorm_evalAtT (hT := hT) (hρ := hρ) (w := w) (T := T) X
  rw [eval_X, gaussNorm_X] at h
  exact h

theorem T_mem_gaussPointRing : T ∈ gaussPointRing w T hT hρ := by
  have h := evalAtT_mem_gaussPointRing (w := w) (T := T) (hT := hT) (hρ := hρ) X
  rwa [eval_X] at h

theorem T_inv_mem_gaussPointRing : T⁻¹ ∈ gaussPointRing w T hT hρ :=
  ⟨1, X, by rw [gaussNorm_X]; exact hρ.ne', by rw [map_one, eval_X, one_div]⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
