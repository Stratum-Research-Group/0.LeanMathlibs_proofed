import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem isFieldOfField_of_zeroAndOneEqSingle (hc : ZeroAndOneEqSingle.{u}) : IsFieldOfField.{u} := by
  intro p _ e he κ _ _ _ M
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, fun {x} hx => ?_⟩
  · have h0 : (0 : TeichmullerSeries p e κ).coeff 0 = (1 : TeichmullerSeries p e κ).coeff 0 := by rw [← h]
    rw [(hc p e he κ).1, (hc p e he κ).2, coeff_zeroSeries, coeff_single_same] at h0
    exact zero_ne_one h0
  · have hα : (teichmullerSeries x : WittHahnSeries p κ) ≠ 0 := fun h => hx (by rw [← RingModel.red_teichmullerSeries (e := e) x, h, map_zero])
    have hu : IsUnit (teichmullerSeries x : WittHahnSeries p κ) := by
      rw [HahnSeries.isUnit_iff]
      have hl : (teichmullerSeries x : WittHahnSeries p κ).leadingCoeff = WittVector.teichmuller p (x.coeff (teichmullerSeries x : WittHahnSeries p κ).order) := by
        rw [HahnSeries.leadingCoeff_eq]; rfl
      have hne : x.coeff (teichmullerSeries x : WittHahnSeries p κ).order ≠ 0 := fun h0 =>
        HahnSeries.leadingCoeff_ne_zero.2 hα (by rw [hl, h0, WittVector.teichmuller_zero])
      rw [hl]
      exact (IsUnit.mk0 _ hne).map (WittVector.teichmuller p)
    have h := hu.map (RingModel.red (e := e) : WittHahnSeries p κ →+* TeichmullerSeries p e κ)
    rw [RingModel.red_teichmullerSeries] at h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    exact ⟨y, hy⟩

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p]

open Classical in
noncomputable def expNegOrder [RingModel p e κ] (x : TeichmullerSeries p e κ) : ℝ := if x = 0 then 0 else Real.exp (-x.order)

theorem expNegOrder_zero [RingModel p e κ] : expNegOrder (0 : TeichmullerSeries p e κ) = 0 := if_pos rfl

theorem expNegOrder_of_ne_zero [RingModel p e κ] {x : TeichmullerSeries p e κ} (hx : x ≠ 0) : expNegOrder x = Real.exp (-x.order) := if_neg hx

theorem expNegOrder_nonneg [RingModel p e κ] (x : TeichmullerSeries p e κ) : 0 ≤ expNegOrder x := by
  by_cases hx : x = 0
  · rw [hx, expNegOrder_zero]
  · rw [expNegOrder_of_ne_zero hx]; exact (Real.exp_pos _).le

theorem expNegOrder_eq_zero_iff [RingModel p e κ] (x : TeichmullerSeries p e κ) : expNegOrder x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, expNegOrder_zero]⟩
  by_contra hx
  rw [expNegOrder_of_ne_zero hx] at h
  exact (Real.exp_pos _).ne' h

theorem expNegOrder_mul (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) [RingModel p e κ] (x y : TeichmullerSeries p e κ) : expNegOrder (x * y) = expNegOrder x * expNegOrder y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, expNegOrder_zero, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, expNegOrder_zero, mul_zero]
  have h := h3 p e he κ x y hx hy
  rw [expNegOrder_of_ne_zero hx, expNegOrder_of_ne_zero hy, expNegOrder_of_ne_zero h.1, h.2.1, neg_add, Real.exp_add]

theorem expNegOrder_add_le (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) [RingModel p e κ] (x y : TeichmullerSeries p e κ) : expNegOrder (x + y) ≤ expNegOrder x + expNegOrder y := by
  by_cases hx : x = 0
  · rw [hx, zero_add, expNegOrder_zero, zero_add]
  by_cases hy : y = 0
  · rw [hy, add_zero, expNegOrder_zero, add_zero]
  by_cases hxy : x + y = 0
  · rw [hxy, expNegOrder_zero]; exact add_nonneg (expNegOrder_nonneg _) (expNegOrder_nonneg _)
  have h := (h3 p e he κ x y hx hy).2.2.2.1 hxy
  rw [expNegOrder_of_ne_zero hx, expNegOrder_of_ne_zero hy, expNegOrder_of_ne_zero hxy]
  rcases min_le_iff.1 h with h | h
  · exact (Real.exp_le_exp.2 (neg_le_neg h)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (neg_le_neg h)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

noncomputable def normAbsoluteValue (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) [RingModel p e κ] : AbsoluteValue (TeichmullerSeries p e κ) ℝ where
  toFun := expNegOrder
  map_mul' := expNegOrder_mul h3 he
  nonneg' := expNegOrder_nonneg
  eq_zero' := expNegOrder_eq_zero_iff
  add_le' := expNegOrder_add_le h3 he

theorem expNegOrder_sub_comm (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) [RingModel p e κ] (x y : TeichmullerSeries p e κ) : expNegOrder (x - y) = expNegOrder (y - x) :=
  (normAbsoluteValue h3 he).map_sub x y

theorem expNegOrder_sub_le (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) [RingModel p e κ] (x y z : TeichmullerSeries p e κ) : expNegOrder (x - z) ≤ expNegOrder (x - y) + expNegOrder (y - z) :=
  (normAbsoluteValue h3 he).sub_le x y z

open Classical in
@[reducible] noncomputable def NormedFieldModel.ofModel (h1 : IsFieldOfField.{u}) (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) [M : RingModel p e κ] : NormedFieldModel p e κ :=
  { M.toCommRing with
    inv := fun x => if h : x = 0 then 0 else Classical.choose ((h1 p e he κ).mul_inv_cancel h)
    exists_pair_ne := (h1 p e he κ).exists_pair_ne
    mul_inv_cancel := fun x hx => by
      change x * dite (x = 0) _ _ = 1
      rw [dif_neg hx]
      exact Classical.choose_spec ((h1 p e he κ).mul_inv_cancel hx)
    inv_zero := dif_pos rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl
    norm := expNegOrder
    dist := fun x y => expNegOrder (x - y)
    dist_self := fun x => by rw [sub_self, expNegOrder_zero]
    dist_comm := expNegOrder_sub_comm h3 he
    dist_triangle := expNegOrder_sub_le h3 he
    eq_of_dist_eq_zero := fun {x y} h => sub_eq_zero.1 ((expNegOrder_eq_zero_iff (x - y)).1 h)
    dist_eq := fun x y => by
      change expNegOrder (x - y) = expNegOrder (-x + y)
      rw [neg_add_eq_sub, expNegOrder_sub_comm h3 he]
    norm_mul := expNegOrder_mul h3 he
    red := M.red
    red_teichmullerSeries := M.red_teichmullerSeries
    ker_red := M.ker_red
    norm_def := fun _ => rfl }

theorem NormedFieldModel.instRingModelOfNormedFieldModel_ofModel (h1 : IsFieldOfField.{u}) (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) [M : RingModel p e κ] :
    @NormedFieldModel.instRingModelOfNormedFieldModel p _ e κ _ _ _ (NormedFieldModel.ofModel h1 h3 he) = M := rfl

end

theorem existsNormedFieldStructure_of_ringModelExists (hm : RingModelExists.{u}) (h1 : IsFieldOfField.{u}) (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) : ExistsNormedFieldStructure.{u} := by
  intro p _ e he κ _ _ _
  obtain ⟨M⟩ := hm p e he κ
  exact ⟨NormedFieldModel.ofModel h1 h3 he⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
