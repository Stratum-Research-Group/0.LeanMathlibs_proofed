import Desingularization.SemistableReduction.EquivariantFamilies.ShiftedRootPresentation
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin Ch.c) (r : ℝ≥0)
  (u : Desingularization.AbsorbingWords.RealHahnSeries κ) (e : Desingularization.AbsorbingWords.RealHahnSeries κ)

def ActsThroughHenselianFunction (x : Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop :=
  ∃ (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) (h : (ValuationIntegerPolynomialRing K u →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ),
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (maxIdealPolynomial K u) h (C (toInteger x hx hv)) ∧
    ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ),
      IsPointOverValuation (valuationAdjoin K u) P → ‖s 0‖ ≤ 1 →
      shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨x, hx⟩ = h (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s)

variable {Ch j r u e}

theorem toInteger_val (x : Desingularization.AbsorbingWords.RealHahnSeries κ) (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) : (toInteger x hx hv).1 = ⟨x, hx⟩ := rfl

theorem evalPoint_restrictPoint_C (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) (x : (valuationAdjoin K u).integer) :
    Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s (C x) = P x.1 := by
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

theorem evalPoint_restrictPoint_X (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s (X 0) = s 0 := by
  simp [Desingularization.HenselianFunctions.evalPoint]

theorem ActsThroughHenselianFunction.add {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ActsThroughHenselianFunction Ch j r u e x) (hy : ActsThroughHenselianFunction Ch j r u e y) :
    ActsThroughHenselianFunction Ch j r u e (x + y) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  obtain ⟨hy1, hy2, g, hg, hg'⟩ := hy
  have hv : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx2 hy2)
  refine ⟨add_mem hx1 hy1, hv, fun π => f π + g π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toInteger (x + y) (add_mem hx1 hy1) hv) : ValuationIntegerPolynomialRing K u) = C (toInteger x hx1 hx2) + C (toInteger y hy1 hy2) := by
      rw [← RingHom.map_add]; rfl
    rw [e1]; exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hf hg
  · beta_reduce
    rw [← hf' P s hP hs, ← hg' P s hP hs, ← map_add]; rfl

theorem ActsThroughHenselianFunction.mul {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ActsThroughHenselianFunction Ch j r u e x) (hy : ActsThroughHenselianFunction Ch j r u e y) :
    ActsThroughHenselianFunction Ch j r u e (x * y) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  obtain ⟨hy1, hy2, g, hg, hg'⟩ := hy
  have hv : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx2 (norm_nonneg _) hy2
  refine ⟨mul_mem hx1 hy1, hv, fun π => f π * g π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toInteger (x * y) (mul_mem hx1 hy1) hv) : ValuationIntegerPolynomialRing K u) = C (toInteger x hx1 hx2) * C (toInteger y hy1 hy2) := by
      rw [← map_mul]; rfl
    rw [e1]; exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul hf hg
  · beta_reduce
    rw [← hf' P s hP hs, ← hg' P s hP hs, ← map_mul]; rfl

theorem ActsThroughHenselianFunction.neg {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ActsThroughHenselianFunction Ch j r u e x) : ActsThroughHenselianFunction Ch j r u e (-x) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  have hv : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  refine ⟨neg_mem hx1, hv, fun π => - f π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toInteger (-x) (neg_mem hx1) hv) : ValuationIntegerPolynomialRing K u) = - C (toInteger x hx1 hx2) := by
      rw [← RingHom.map_neg]; rfl
    rw [e1]; exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg hf
  · beta_reduce
    rw [← hf' P s hP hs, ← map_neg]; rfl

theorem ActsThroughHenselianFunction.inv_of_norm_eq_one {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ActsThroughHenselianFunction Ch j r u e x) (h1 : ‖x‖ = 1) : ActsThroughHenselianFunction Ch j r u e x⁻¹ := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  have hv : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
  have hx0 : x ≠ 0 := by rintro rfl; simp at h1
  refine ⟨inv_mem hx1, hv, fun π => (f π)⁻¹, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_inv hf ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toInteger x⁻¹ (inv_mem hx1) hv) : ValuationIntegerPolynomialRing K u) * C (toInteger x hx1 hx2) - 1 = 0 := by
      rw [← map_mul, sub_eq_zero]
      have : toInteger x⁻¹ (inv_mem hx1) hv * toInteger x hx1 hx2 = 1 :=
        Subtype.ext (Subtype.ext (by simp [toInteger, hx0]))
      rw [this, map_one]
    rw [e1]; exact Ideal.zero_mem _
  · beta_reduce
    rw [← hf' P s hP hs, ← map_inv₀]; rfl

theorem ActsThroughHenselianFunction.algebraMap (c : k) (htriv : ∀ c : k, ‖Algebra.algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) :
    ActsThroughHenselianFunction Ch j r u e (Algebra.algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) := by
  have hx : Algebra.algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c ∈ K ⊔ k⟮u⟯ := IntermediateField.algebraMap_mem _ c
  refine ⟨hx, htriv c, fun π => π (C (toInteger _ hx (htriv c))), Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_restrictPoint_C]
  have : (⟨Algebra.algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c, hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) =
      Algebra.algebraMap k _ c := rfl
  change _ = P ⟨Algebra.algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c, hx⟩
  rw [this, AlgHom.commutes, AlgHom.commutes]

section
variable (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
include H he

theorem mul_mem_sup_adjoin : e * u ∈ K ⊔ k⟮u⟯ := by
  rcases he with rfl | rfl
  · simpa using mem_sup_adjoin u
  · simpa using neg_mem (mem_sup_adjoin u)

theorem norm_adjoined_eq : ‖u‖ = r := (norm_eq_and_norm_coeff_le_of_isGaussTuple H.gauss).1 0

theorem norm_mul_lt_one : ‖e * u‖ < 1 := by
  have h1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  rw [norm_mul, h1, one_mul, norm_adjoined_eq H he]
  exact_mod_cast H.r1

theorem norm_mul_le_one_of_norm_le_one {s : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) : ‖e * s‖ ≤ 1 := by
  have h1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  rwa [norm_mul, h1, one_mul]

theorem apply_mul_adjoined (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    P ⟨e * u, mul_mem_sup_adjoin H he⟩ = e * P ⟨u, mem_sup_adjoin u⟩ := by
  rcases he with rfl | rfl
  · simp only [one_mul]
  · have : (⟨-1 * u, mul_mem_sup_adjoin H (Or.inr rfl)⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) =
        -⟨u, mem_sup_adjoin u⟩ := Subtype.ext (by simp)
    rw [this, map_neg]; ring

theorem ActsThroughHenselianFunction.adjoined : ActsThroughHenselianFunction Ch j r u e u := by
  have hu1 : ‖u‖ ≤ 1 := by rw [norm_adjoined_eq H he]; exact_mod_cast H.r1.le
  refine ⟨mem_sup_adjoin u, hu1, fun π => π (C (toInteger u (mem_sup_adjoin u) hu1)), Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_restrictPoint_C]
  exact shiftAction_apply_u H hP (norm_mul_le_one_of_norm_le_one H he hs)

theorem shiftAction_coordinates (l : Ch.CoordinateIndex) {P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    {s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : IsPointOverValuation (valuationAdjoin K u) P) (hs : ‖s 0‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨Ch.coordinates l, coordinates_mem_sup_adjoin Ch u l⟩ =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s (shiftedCoordinates Ch j e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he).le l) := by
  have h1 := (isShiftFixingGenerator_shiftAction_and_sameGraded H hP (norm_mul_le_one_of_norm_le_one H he hs)).1.1.2 l ⟨Ch.coordinates l, localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch l)⟩ rfl
  simp only [AlgHom.comp_apply] at h1
  change shiftAction P (e * s 0) ⟨Ch.coordinates l, coordinates_mem_sup_adjoin Ch u l⟩ = _
  refine h1.trans ?_
  have e2 : P (IntermediateField.inclusion (le_sup_adjoin u) ⟨Ch.coordinates l, localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch l)⟩) =
      P (coordinatesInInteger Ch u l).1 := rfl
  simp only [shiftedCoordinates, RingHom.map_add]
  split_ifs
  · rw [map_mul, evalPoint_restrictPoint_C, evalPoint_restrictPoint_X, evalPoint_restrictPoint_C, toInteger_val, apply_mul_adjoined H he, e2]; ring
  · rw [map_zero, add_zero, add_zero, evalPoint_restrictPoint_C, e2]

theorem ActsThroughHenselianFunction.coordinates (l : Ch.CoordinateIndex) : ActsThroughHenselianFunction Ch j r u e (Ch.coordinates l) := by
  refine ⟨coordinates_mem_sup_adjoin Ch u l, norm_coordinates_le_one Ch l, fun π => π (shiftedCoordinates Ch j e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he).le l),
    Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _) ?_, fun P s hP hs => shiftAction_coordinates H he l hP hs⟩
  simp only [shiftedCoordinates, coordinatesInInteger, add_sub_cancel_left]
  split_ifs
  · exact Ideal.mul_mem_right _ _ (C_mem_maxIdealPolynomial_of_norm_lt_one u _ (norm_mul_lt_one H he))
  · exact Ideal.zero_mem _

end

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
