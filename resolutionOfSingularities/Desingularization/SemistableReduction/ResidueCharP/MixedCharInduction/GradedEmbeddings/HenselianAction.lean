import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ActsThroughHenselianFunction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing C_mem_maxIdealExtension_of_norm_lt_one ActsThroughHenselianFunction ActsThroughHenselianFunction.add ActsThroughHenselianFunction.algebraMap ActsThroughHenselianFunction.inv_of_norm_eq_one ActsThroughHenselianFunction.mul ActsThroughHenselianFunction.neg ActsThroughHenselianFunction.coord ActsThroughHenselianFunction.adjoined ActsThroughHenselianFunction.complementCoord StandingHypotheses maxIdealExtension apply_e_mul_u ring_subset norm_le_one_of_mem_ring startingAction isStartingAction_startingAction startingAction_coord startingAction_apply_u startingAction_boundaryCoord startingAction_complementCoord e_mul_u_mem_sup_adjoin norm_e_mul_u_lt_one norm_e_mul_le_one le_sup_adjoin_simple complementCoord_mul_prod_boundaryCoord_eq_pi mem_sup_adjoin_simple evalPoint_C evalPoint_X shiftedCoord coordInValuationRing coord_mem_ring coord_mem_sup_adjoin norm_coord_le_one toValuationRing toValuationRing_val norm_u adjoinValuation complementCoord_mem_sup_adjoin
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} (Ch : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin Ch.c) (r : ℝ≥0)
  (u : OfResidueField κ) (e : OfResidueField κ)

def ActsHenselianly (x : OfResidueField κ) : Prop :=
  ∃ (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) (h : (ValuationRingPoly K u →+* OfResidueField κ) → OfResidueField κ),
    IsHenselianFunctionWithResidue (maximalExtendedIdeal K u) h (C (toValuationRing x hx hv)) ∧
    ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ),
      IsIsometricPoint (adjoinValuation K u) P → ‖s 0‖ ≤ 1 →
      shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨x, hx⟩ = h (evalPoint (restrictPoint P (adjoinValuation K u).integer) s)

variable {Ch j r u e}

theorem toValuationRing_val (x : OfResidueField κ) (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) : (toValuationRing x hx hv).1 = ⟨x, hx⟩ := rfl

theorem evalPoint_C (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ)
    (s : Fin 1 → OfResidueField κ) (x : (adjoinValuation K u).integer) :
    evalPoint (restrictPoint P (adjoinValuation K u).integer) s (C x) = P x.1 := by
  simp [evalPoint, restrictPoint]

theorem evalPoint_X (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ)
    (s : Fin 1 → OfResidueField κ) : evalPoint (restrictPoint P (adjoinValuation K u).integer) s (X 0) = s 0 := by
  simp [evalPoint]

theorem ActsHenselianly.add {x y : OfResidueField κ} (hx : ActsHenselianly Ch j r u e x) (hy : ActsHenselianly Ch j r u e y) :
    ActsHenselianly Ch j r u e (x + y) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  obtain ⟨hy1, hy2, g, hg, hg'⟩ := hy
  have hv : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx2 hy2)
  refine ⟨add_mem hx1 hy1, hv, fun π => f π + g π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing (x + y) (add_mem hx1 hy1) hv) : ValuationRingPoly K u) = C (toValuationRing x hx1 hx2) + C (toValuationRing y hy1 hy2) := by
      rw [← RingHom.map_add]; rfl
    rw [e1]; exact IsHenselianFunction.isHenselianFunctionWithResidue_add hf hg
  · beta_reduce
    rw [← hf' P s hP hs, ← hg' P s hP hs, ← map_add]; rfl

theorem ActsHenselianly.mul {x y : OfResidueField κ} (hx : ActsHenselianly Ch j r u e x) (hy : ActsHenselianly Ch j r u e y) :
    ActsHenselianly Ch j r u e (x * y) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  obtain ⟨hy1, hy2, g, hg, hg'⟩ := hy
  have hv : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx2 (norm_nonneg _) hy2
  refine ⟨mul_mem hx1 hy1, hv, fun π => f π * g π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing (x * y) (mul_mem hx1 hy1) hv) : ValuationRingPoly K u) = C (toValuationRing x hx1 hx2) * C (toValuationRing y hy1 hy2) := by
      rw [← map_mul]; rfl
    rw [e1]; exact IsHenselianFunction.isHenselianFunctionWithResidue_mul hf hg
  · beta_reduce
    rw [← hf' P s hP hs, ← hg' P s hP hs, ← map_mul]; rfl

theorem ActsHenselianly.neg {x : OfResidueField κ} (hx : ActsHenselianly Ch j r u e x) : ActsHenselianly Ch j r u e (-x) := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  have hv : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  refine ⟨neg_mem hx1, hv, fun π => - f π, ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing (-x) (neg_mem hx1) hv) : ValuationRingPoly K u) = - C (toValuationRing x hx1 hx2) := by
      rw [← map_neg]; rfl
    rw [e1]; exact IsHenselianFunction.isHenselianFunctionWithResidue_neg hf
  · beta_reduce
    rw [← hf' P s hP hs, ← map_neg]; rfl

theorem ActsHenselianly.inv_of_norm_eq_one {x : OfResidueField κ} (hx : ActsHenselianly Ch j r u e x) (h1 : ‖x‖ = 1) : ActsHenselianly Ch j r u e x⁻¹ := by
  obtain ⟨hx1, hx2, f, hf, hf'⟩ := hx
  have hv : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
  have hx0 : x ≠ 0 := by rintro rfl; simp at h1
  refine ⟨inv_mem hx1, hv, fun π => (f π)⁻¹, IsHenselianFunction.isHenselianFunctionWithResidue_inv hf ?_, fun P s hP hs => ?_⟩
  · have e1 : (C (toValuationRing x⁻¹ (inv_mem hx1) hv) : ValuationRingPoly K u) * C (toValuationRing x hx1 hx2) - 1 = 0 := by
      rw [← map_mul, sub_eq_zero]
      have : toValuationRing x⁻¹ (inv_mem hx1) hv * toValuationRing x hx1 hx2 = 1 :=
        Subtype.ext (Subtype.ext (by simp [toValuationRing, hx0]))
      rw [this, map_one]
    rw [e1]; exact Ideal.zero_mem _
  · beta_reduce
    rw [← hf' P s hP hs, ← map_inv₀]; rfl

theorem ActsHenselianly.algebraMap (c : k) (hc : ‖Algebra.algebraMap k (OfResidueField κ) c‖ ≤ 1) :
    ActsHenselianly Ch j r u e (Algebra.algebraMap k (OfResidueField κ) c) := by
  have hx : Algebra.algebraMap k (OfResidueField κ) c ∈ K ⊔ k⟮u⟯ := IntermediateField.algebraMap_mem _ c
  refine ⟨hx, hc, fun π => π (C (toValuationRing _ hx hc)), IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_C]
  have : (⟨Algebra.algebraMap k (OfResidueField κ) c, hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) =
      Algebra.algebraMap k _ c := rfl
  change _ = P ⟨Algebra.algebraMap k (OfResidueField κ) c, hx⟩
  rw [this, AlgHom.commutes, AlgHom.commutes]

section
variable (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
include H he

theorem mul_generator_mem_sup_adjoin : e * u ∈ K ⊔ k⟮u⟯ := by
  rcases he with rfl | rfl
  · simpa using mem_sup_adjoin_simple u
  · simpa using neg_mem (mem_sup_adjoin_simple u)

theorem norm_generator : ‖u‖ = r := (norm_le_norm_eval₂_of_isGaussTuple H.gauss).1 0

theorem norm_mul_generator_lt_one : ‖e * u‖ < 1 := by
  have h1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  rw [norm_mul, h1, one_mul, norm_generator H he]
  exact_mod_cast H.r1

theorem norm_mul_le_one {s : OfResidueField κ} (hs : ‖s‖ ≤ 1) : ‖e * s‖ ≤ 1 := by
  have h1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  rwa [norm_mul, h1, one_mul]

theorem apply_mul_generator (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) :
    P ⟨e * u, mul_generator_mem_sup_adjoin H he⟩ = e * P ⟨u, mem_sup_adjoin_simple u⟩ := by
  rcases he with rfl | rfl
  · simp only [one_mul]
  · have : (⟨-1 * u, mul_generator_mem_sup_adjoin H (Or.inr rfl)⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) =
        -⟨u, mem_sup_adjoin_simple u⟩ := Subtype.ext (by simp)
    rw [this, map_neg]; ring

theorem ActsHenselianly.generator : ActsHenselianly Ch j r u e u := by
  have hu1 : ‖u‖ ≤ 1 := by rw [norm_generator H he]; exact_mod_cast H.r1.le
  refine ⟨mem_sup_adjoin_simple u, hu1, fun π => π (C (toValuationRing u (mem_sup_adjoin_simple u) hu1)), IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_C]
  exact shiftAction_generator H hP (norm_mul_le_one H he hs)

theorem shiftAction_coord (l : Ch.CoordinateIndex) {P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ}
    {s : Fin 1 → OfResidueField κ} (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨Ch.coord l, coord_mem_sup_adjoin Ch u l⟩ =
      evalPoint (restrictPoint P (adjoinValuation K u).integer) s (shiftedCoordinate Ch j e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he).le l) := by
    have h1 := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hP (norm_mul_le_one H he hs)).1.1.2 l ⟨Ch.coord l, ring_subset Ch (t_mem_ring Ch l)⟩ rfl
    simp only [AlgHom.comp_apply] at h1
    change shiftAction P (e * s 0) ⟨Ch.coord l, coord_mem_sup_adjoin Ch u l⟩ = _
    refine h1.trans ?_
    have e2 : P (IntermediateField.inclusion (le_sup_adjoin_simple u) ⟨Ch.coord l, ring_subset Ch (t_mem_ring Ch l)⟩) =
        P (coordinateInValuationRing Ch u l).1 := rfl
    simp only [shiftedCoordinate, RingHom.map_add]
    split_ifs
    · rw [map_mul, evalPoint_C, evalPoint_X, evalPoint_C, toValuationRing_val, apply_mul_generator H he, e2]; ring
    · rw [map_zero, add_zero, add_zero, evalPoint_C, e2]

theorem ActsHenselianly.coord (l : Ch.CoordinateIndex) : ActsHenselianly Ch j r u e (Ch.coord l) := by
  refine ⟨coord_mem_sup_adjoin Ch u l, norm_coord_le_one Ch l, fun π => π (shiftedCoordinate Ch j e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he).le l),
    IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (IsHenselianFunction.isHenselianFunctionWithResidue_apply _) ?_, fun P s hP hs => shiftAction_coord H he l hP hs⟩
  simp only [shiftedCoordinate, coordinateInValuationRing, add_sub_cancel_left]
  split_ifs
  · exact Ideal.mul_mem_right _ _ (C_mem_of_norm_lt_one u _ (norm_mul_generator_lt_one H he))
  · exact Ideal.zero_mem _

theorem shiftAction_boundaryCoord (i : Fin Ch.r) {P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ}
    {s : Fin 1 → OfResidueField κ} (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ =
      P ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ := by
  rw [shiftAction_coord H he (Sum.inl i) hP hs]
  simp only [shiftedCoordinate]
  rw [if_neg (by simp), add_zero, evalPoint_C]
  rfl

omit H he in
theorem complementCoord_mem_sup_adjoin : Ch.x0 ∈ K ⊔ k⟮u⟯ := le_sup_adjoin_simple u (ring_subset Ch Ch.x0_mem.1)

omit H he in
theorem complementCoord_mul_prod_boundaryCoord (ψ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) :
    ψ ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ * ∏ i, ψ ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ = Algebra.algebraMap k (OfResidueField κ) Ch.π := by
  have e : (⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) *
      ∏ i, ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ = Algebra.algebraMap k _ Ch.π :=
    Subtype.ext (by push_cast; exact Ch.prod_eq)
  rw [← map_prod, ← map_mul, e, AlgHom.commutes]

theorem shiftAction_complementCoord {P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ}
    {s : Fin 1 → OfResidueField κ} (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ = P ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ := by
  have h1 := complementCoord_mul_prod_boundaryCoord (Ch := Ch) (u := u) (shiftAction (C := Ch) (j := j) (r := r) P (e * s 0))
  have h2 := complementCoord_mul_prod_boundaryCoord (Ch := Ch) (u := u) P
  simp only [shiftAction_boundaryCoord H he _ hP hs] at h1
  have h0 : ∏ i, P ⟨Ch.coord (Sum.inl i), coord_mem_sup_adjoin Ch u (Sum.inl i)⟩ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero P).2 fun h => Ch.valIndep.1 i (congrArg Subtype.val h)
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

theorem ActsHenselianly.complementCoord : ActsHenselianly Ch j r u e Ch.x0 := by
  refine ⟨complementCoord_mem_sup_adjoin, norm_le_one_of_mem_ring Ch Ch.x0_mem.1, fun π => π (C (toValuationRing Ch.x0 complementCoord_mem_sup_adjoin (norm_le_one_of_mem_ring Ch Ch.x0_mem.1))),
    IsHenselianFunction.isHenselianFunctionWithResidue_apply _, fun P s hP hs => ?_⟩
  beta_reduce
  rw [evalPoint_C]
  exact shiftAction_complementCoord H he hP hs

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
