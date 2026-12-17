import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnGroundValuationRing
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin Ch.c) (r : ℝ≥0)
  (u : AbsorbingWords.RealHahnSeriesField κ) (e : AbsorbingWords.RealHahnSeriesField κ)

def ActsThroughHenselianFunction (x : AbsorbingWords.RealHahnSeriesField κ) : Prop :=
  ∃ (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) (h : (ParamPolyRing K u →+* AbsorbingWords.RealHahnSeriesField κ) → AbsorbingWords.RealHahnSeriesField κ),
    IsHenselianFunctionWithResidue (maxIdealExtension K u) h (C (toValuationRing x hx hv)) ∧
    ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ),
      IsIsometricPoint (adjoinValuation K u) P → ‖s 0‖ ≤ 1 →
      startingAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨x, hx⟩ = h (evalPoint (restrictPoint P (adjoinValuation K u).integer) s)

variable {Ch j r u e}

theorem toValuationRing_val (x : AbsorbingWords.RealHahnSeriesField κ) (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) : (toValuationRing x hx hv).1 = ⟨x, hx⟩ := rfl

theorem evalPoint_C (P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    (s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ) (x : (adjoinValuation K u).integer) :
    evalPoint (restrictPoint P (adjoinValuation K u).integer) s (C x) = P x.1 := by
  simp [evalPoint, restrictPoint]

theorem evalPoint_X (P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    (s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ) : evalPoint (restrictPoint P (adjoinValuation K u).integer) s (X 0) = s 0 := by
  simp [evalPoint]

theorem ActsThroughHenselianFunction.add {x y : AbsorbingWords.RealHahnSeriesField κ} (hx : ActsThroughHenselianFunction Ch j r u e x) (hy : ActsThroughHenselianFunction Ch j r u e y) :
    ActsThroughHenselianFunction Ch j r u e (x + y) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  obtain ⟨hy1, hy2, g, hg, hg'⟩ := hy
  have hv : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx2 hy2)
  refine ⟨add_mem hx1 hy1, hv, fun π => f π + g π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing (x + y) (add_mem hx1 hy1) hv) : ParamPolyRing K u) = C (toValuationRing x hx1 hx2) + C (toValuationRing y hy1 hy2) := by
      rw [← RingHom.map_add]; rfl
    rw [e1]; exact IsHenselianFunction.isHenselianFunctionWithResidue_add hf hg
  · beta_reduce
    rw [← hf' P s hP hs, ← hg' P s hP hs, ← map_add]; rfl

theorem ActsThroughHenselianFunction.mul {x y : AbsorbingWords.RealHahnSeriesField κ} (hx : ActsThroughHenselianFunction Ch j r u e x) (hy : ActsThroughHenselianFunction Ch j r u e y) :
    ActsThroughHenselianFunction Ch j r u e (x * y) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  obtain ⟨hy1, hy2, g, hg, hg'⟩ := hy
  have hv : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx2 (norm_nonneg _) hy2
  refine ⟨mul_mem hx1 hy1, hv, fun π => f π * g π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing (x * y) (mul_mem hx1 hy1) hv) : ParamPolyRing K u) = C (toValuationRing x hx1 hx2) * C (toValuationRing y hy1 hy2) := by
      rw [← map_mul]; rfl
    rw [e1]; exact IsHenselianFunction.isHenselianFunctionWithResidue_mul hf hg
  · beta_reduce
    rw [← hf' P s hP hs, ← hg' P s hP hs, ← map_mul]; rfl

theorem ActsThroughHenselianFunction.neg {x : AbsorbingWords.RealHahnSeriesField κ} (hx : ActsThroughHenselianFunction Ch j r u e x) : ActsThroughHenselianFunction Ch j r u e (-x) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  have hv : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  refine ⟨neg_mem hx1, hv, fun π => - f π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing (-x) (neg_mem hx1) hv) : ParamPolyRing K u) = - C (toValuationRing x hx1 hx2) := by
      rw [← RingHom.map_neg]; rfl
    rw [e1]; exact IsHenselianFunction.isHenselianFunctionWithResidue_neg hf
  · beta_reduce
    rw [← hf' P s hP hs, ← map_neg]; rfl

theorem ActsThroughHenselianFunction.inv_of_norm_eq_one {x : AbsorbingWords.RealHahnSeriesField κ} (hx : ActsThroughHenselianFunction Ch j r u e x) (h1 : ‖x‖ = 1) : ActsThroughHenselianFunction Ch j r u e x⁻¹ := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  have hv : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
  have hx0 : x ≠ 0 := by rintro rfl; simp at h1
  refine ⟨inv_mem hx1, hv, fun π => (f π)⁻¹, IsHenselianFunction.isHenselianFunctionWithResidue_inv hf ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing x⁻¹ (inv_mem hx1) hv) : ParamPolyRing K u) * C (toValuationRing x hx1 hx2) - 1 = 0 := by
      rw [← map_mul, sub_eq_zero]
      have : toValuationRing x⁻¹ (inv_mem hx1) hv * toValuationRing x hx1 hx2 = 1 :=
        Subtype.ext (Subtype.ext (by simp [toValuationRing, hx0]))
      rw [this, map_one]
    rw [e1]; exact Ideal.zero_mem _
  · beta_reduce
    rw [← hf' P s hP hs, ← map_inv₀]; rfl

theorem ActsThroughHenselianFunction.algebraMap (c : k) (hc : ‖Algebra.algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c‖ ≤ 1) :
    ActsThroughHenselianFunction Ch j r u e (Algebra.algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c) := by
  have hx : Algebra.algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c ∈ K ⊔ k⟮u⟯ := IntermediateField.algebraMap_mem _ c
  refine ⟨hx, hc, fun π => π (C (toValuationRing _ hx hc)), IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_C]
  have : (⟨Algebra.algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c, hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) =
      Algebra.algebraMap k _ c := rfl
  change _ = P ⟨Algebra.algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c, hx⟩
  rw [this, AlgHom.commutes, AlgHom.commutes]

section
variable (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
include H he

theorem e_mul_u_mem_sup_adjoin : e * u ∈ K ⊔ k⟮u⟯ := by
  rcases he with rfl | rfl
  · simpa using mem_sup_adjoin_simple u
  · simpa using neg_mem (mem_sup_adjoin_simple u)

theorem norm_u : ‖u‖ = r := (norm_le_norm_eval₂_of_isGaussTuple H.gauss).1 0

theorem norm_e_mul_u_lt_one : ‖e * u‖ < 1 := by
  have h1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  rw [norm_mul, h1, one_mul, norm_u H he]
  exact_mod_cast H.r1

theorem norm_e_mul_le_one {s : AbsorbingWords.RealHahnSeriesField κ} (hs : ‖s‖ ≤ 1) : ‖e * s‖ ≤ 1 := by
  have h1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  rwa [norm_mul, h1, one_mul]

theorem apply_e_mul_u (P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) :
    P ⟨e * u, e_mul_u_mem_sup_adjoin H he⟩ = e * P ⟨u, mem_sup_adjoin_simple u⟩ := by
  rcases he with rfl | rfl
  · simp only [one_mul]
  · have : (⟨-1 * u, e_mul_u_mem_sup_adjoin H (Or.inr rfl)⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) =
        -⟨u, mem_sup_adjoin_simple u⟩ := Subtype.ext (by simp)
    rw [this, map_neg]; ring

theorem ActsThroughHenselianFunction.adjoined : ActsThroughHenselianFunction Ch j r u e u := by
  have hu1 : ‖u‖ ≤ 1 := by rw [norm_u H he]; exact_mod_cast H.r1.le
  refine ⟨mem_sup_adjoin_simple u, hu1, fun π => π (C (toValuationRing u (mem_sup_adjoin_simple u) hu1)), IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_C]
  exact startingAction_apply_u H hP (norm_e_mul_le_one H he hs)

theorem startingAction_coord (l : Ch.CoordinateIndex) {P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ}
    {s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ} (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    startingAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨Ch.coord l, coord_mem_sup_adjoin Ch u l⟩ =
      evalPoint (restrictPoint P (adjoinValuation K u).integer) s (shiftedCoord Ch j e (e_mul_u_mem_sup_adjoin H he) (norm_e_mul_u_lt_one H he).le l) := by
    have h1 := (isStartingAction_startingAction H hP (norm_e_mul_le_one H he hs)).1.1.2 l ⟨Ch.coord l, ring_subset Ch (coord_mem_ring Ch l)⟩ rfl
    simp only [AlgHom.comp_apply] at h1
    change startingAction P (e * s 0) ⟨Ch.coord l, coord_mem_sup_adjoin Ch u l⟩ = _
    refine h1.trans ?_
    have e2 : P (IntermediateField.inclusion (le_sup_adjoin_simple u) ⟨Ch.coord l, ring_subset Ch (coord_mem_ring Ch l)⟩) =
        P (coordInValuationRing Ch u l).1 := rfl
    simp only [shiftedCoord, RingHom.map_add]
    split_ifs
    · rw [map_mul, evalPoint_C, evalPoint_X, evalPoint_C, toValuationRing_val, apply_e_mul_u H he, e2]; ring
    · rw [map_zero, add_zero, add_zero, evalPoint_C, e2]

theorem ActsThroughHenselianFunction.coord (l : Ch.CoordinateIndex) : ActsThroughHenselianFunction Ch j r u e (Ch.coord l) := by
  refine ⟨coord_mem_sup_adjoin Ch u l, norm_coord_le_one Ch l, fun π => π (shiftedCoord Ch j e (e_mul_u_mem_sup_adjoin H he) (norm_e_mul_u_lt_one H he).le l),
    IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (IsHenselianFunction.isHenselianFunctionWithResidue_apply _) ?_, fun P s hP hs => startingAction_coord H he l hP hs⟩
  simp only [shiftedCoord, coordInValuationRing, add_sub_cancel_left]
  split_ifs
  · exact Ideal.mul_mem_right _ _ (C_mem_maxIdealExtension_of_norm_lt_one u _ (norm_e_mul_u_lt_one H he))
  · exact Ideal.zero_mem _

theorem startingAction_boundaryCoord (i : Fin Ch.r) {P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ}
    {s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ} (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    startingAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ =
      P ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ := by
  rw [startingAction_coord H he (Sum.inl i) hP hs]
  simp only [shiftedCoord]
  rw [if_neg (by simp), add_zero, evalPoint_C]
  rfl

omit H he in
theorem complementCoord_mem_sup_adjoin : Ch.x0 ∈ K ⊔ k⟮u⟯ := le_sup_adjoin_simple u (ring_subset Ch Ch.x0_mem.1)

omit H he in
theorem complementCoord_mul_prod_boundaryCoord_eq_pi (ψ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) :
    ψ ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ * ∏ i, ψ ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ = algebraMap k (AbsorbingWords.RealHahnSeriesField κ) Ch.π := by
  have e : (⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) *
      ∏ i, ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ = algebraMap k _ Ch.π :=
    Subtype.ext (by push_cast; exact Ch.prod_eq)
  rw [← map_prod, ← map_mul, e, AlgHom.commutes]

theorem startingAction_complementCoord {P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ}
    {s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ} (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    startingAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ = P ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ := by
  have h1 := complementCoord_mul_prod_boundaryCoord_eq_pi (Ch := Ch) (u := u) (startingAction (C := Ch) (j := j) (r := r) P (e * s 0))
  have h2 := complementCoord_mul_prod_boundaryCoord_eq_pi (Ch := Ch) (u := u) P
  simp only [startingAction_boundaryCoord H he _ hP hs] at h1
  have h0 : ∏ i, P ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero P).2 fun h => Ch.valIndep.1 i (congrArg Subtype.val h)
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

theorem ActsThroughHenselianFunction.complementCoord : ActsThroughHenselianFunction Ch j r u e Ch.x0 := by
  refine ⟨complementCoord_mem_sup_adjoin, norm_le_one_of_mem_ring Ch Ch.x0_mem.1, fun π => π (C (toValuationRing Ch.x0 complementCoord_mem_sup_adjoin (norm_le_one_of_mem_ring Ch Ch.x0_mem.1))),
    IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_C]
  exact startingAction_complementCoord H he hP hs

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
