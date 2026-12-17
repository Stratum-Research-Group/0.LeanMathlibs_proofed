import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.LeadingCoeffAlgebraicity

open scoped NNReal
open Cardinal Algebra

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_finset_isAlgebraic_adjoin_of_le {W : Type u} [Field W] (F₁ L : Subfield W) (hFL : F₁ ≤ L) (t : Finset W)
    (ht : ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set W)) x) :
    letI : Algebra F₁ L := (Subfield.inclusion hFL).toAlgebra
    ∃ t' : Finset L, ∀ x : L, IsAlgebraic (IntermediateField.adjoin F₁ (t' : Set L)) x := by
  letI : Algebra F₁ L := (Subfield.inclusion hFL).toAlgebra
  obtain ⟨M, tM, hM, hMalg⟩ := exists_intermediateField_isAlgebraic_adjoin_finset F₁ t
  let ι : L →ₐ[F₁] M :=
    { toFun := fun x => ⟨x, hM x (ht x x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have h1 : trdeg F₁ L ≤ trdeg F₁ M := trdeg_le_of_injective ι ι.toRingHom.injective
  have h0 : Algebra.IsAlgebraic (IntermediateField.adjoin F₁ (tM : Set M)) M := ⟨hMalg⟩
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin F₁ (tM : Set M)) M :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin F₁ (tM : Set M)) _
  have h3 : trdeg F₁ M < ℵ₀ := lt_of_le_of_lt (Algebra.IsAlgebraic.trdeg_le_cardinalMk F₁ (tM : Set M))
    (Cardinal.mk_lt_aleph0_iff.2 (Finite.of_fintype _))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F₁ L
  have hsfin : s.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hs.cardinalMk_eq_trdeg]
    exact lt_of_le_of_lt h1 h3
  refine ⟨hsfin.toFinset, fun x => ?_⟩
  have h4 := hs.isAlgebraic_field
  rw [Subtype.range_coe] at h4
  rw [hsfin.coe_toFinset]
  exact h4.isAlgebraic x

theorem order_eq_of_coeff_eq_zero_iff {p : ℕ} {e : ℝ} {R R' : Type u} [Zero R] [Zero R'] (x : TeichmullerSeries p e R) (y : TeichmullerSeries p e R')
    (h : ∀ g, y.coeff g = 0 ↔ x.coeff g = 0) : y.order = x.order := by
  by_cases hx : x = zeroSeries
  · have hy : y = zeroSeries := ext fun g => (h g).2 (by rw [hx]; rfl)
    rw [hx, hy]
    change (0 : HahnSeries ℝ R').order = (0 : HahnSeries ℝ R).order
    rw [HahnSeries.order_zero, HahnSeries.order_zero]
  · have hy : y ≠ zeroSeries := fun hy => hx (ext fun g => (h g).1 (by rw [hy]; rfl))
    exact le_antisymm (order_le_of_coeff_ne_zero fun h1 => coeff_order_ne_zero_of_ne_zeroSeries hx ((h _).1 h1))
      (order_le_of_coeff_ne_zero fun h1 => coeff_order_ne_zero_of_ne_zeroSeries hy ((h _).2 h1))

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]

theorem norm_ringEquiv_apply_of_coeff_eq_zero_iff (T : TeichmullerSeries p e κ ≃+* TeichmullerSeries p e κ) (h : ∀ x g, (T x).coeff g = 0 ↔ x.coeff g = 0) (x : TeichmullerSeries p e κ) :
    ‖T x‖ = ‖x‖ := by
  rw [NormedFieldModel.norm_def, NormedFieldModel.norm_def, order_eq_of_coeff_eq_zero_iff x (T x) (h x)]
  by_cases hx : x = 0
  · rw [if_pos hx, if_pos (by rw [hx, map_zero])]
  · rw [if_neg hx, if_neg (fun h1 => hx ((map_eq_zero_iff T T.injective).1 h1))]

theorem ne_zero_and_order_eq_of_norm_eq_exp {x : TeichmullerSeries p e κ} {g : ℝ} (hx : ‖x‖ = Real.exp (-g)) : x ≠ 0 ∧ x.order = g := by
  rw [NormedFieldModel.norm_def] at hx
  split_ifs at hx with h
  · exact absurd hx (Real.exp_pos _).ne
  · exact ⟨h, by have := Real.exp_injective hx; linarith⟩

noncomputable def mapCoeffRingEquiv (h2 : MapIsRingHom.{u}) (he : 0 < e) (τ : κ ≃+* κ) : TeichmullerSeries p e κ ≃+* TeichmullerSeries p e κ where
  toFun := map (τ : κ →+* κ)
  invFun := map (τ.symm : κ →+* κ)
  left_inv x := ext fun g => by simp
  right_inv x := ext fun g => by simp
  map_mul' := (h2 p e he κ κ (τ : κ →+* κ)).2.1
  map_add' := (h2 p e he κ κ (τ : κ →+* κ)).1

noncomputable def twistRingEquiv (hTw : TwistIsRingHom.{u}) (he : 0 < e) (χ : Multiplicative ℝ →* κˣ) (hχ : χ (Multiplicative.ofAdd e) = 1) :
    TeichmullerSeries p e κ ≃+* TeichmullerSeries p e κ where
  toFun := twist (fun g => (χ (Multiplicative.ofAdd g) : κ))
  invFun := twist (fun g => (((χ (Multiplicative.ofAdd g))⁻¹ : κˣ) : κ))
  left_inv x := ext fun g => by simp [mul_assoc]
  right_inv x := ext fun g => by simp [mul_assoc]
  map_mul' := (hTw p e he κ χ hχ).2.1
  map_add' := (hTw p e he κ χ hχ).1

end

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
