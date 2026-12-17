import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.LeadingCoeffAlgebraicity
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.CharacterTwist
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus
open scoped NNReal
open Cardinal Algebra

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraic_adjoin_finset_of_le {W : Type u} [Field W] (F₁ L : Subfield W) (hFL : F₁ ≤ L) (t : Finset W)
    (ht : ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set W)) x) :
    letI : Algebra F₁ L := (Subfield.inclusion hFL).toAlgebra
    ∃ t' : Finset L, ∀ x : L, IsAlgebraic (IntermediateField.adjoin F₁ (t' : Set L)) x := by
  letI : Algebra F₁ L := (Subfield.inclusion hFL).toAlgebra
  obtain ⟨M, tM, hM, hMalg⟩ := exists_intermediateField_isAlgebraic_adjoin F₁ t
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

theorem order_eq_of_coeff_eq_zero_iff {R R' : Type u} [Field R] [Field R'] (x : RealHahnSeriesField R) (y : RealHahnSeriesField R')
    (h : ∀ g, y.coeff g = 0 ↔ x.coeff g = 0) : y.order = x.order := by
  by_cases hx : x = zeroSeries
  · have hy : y = zeroSeries := RealHahnSeriesField.ext fun g => (h g).2 (by rw [hx]; rfl)
    rw [hx, hy]
    change (0 : HahnSeries ℝ R').order = (0 : HahnSeries ℝ R).order
    rw [HahnSeries.order_zero, HahnSeries.order_zero]
  · have hy : y ≠ zeroSeries := fun hy => hx (RealHahnSeriesField.ext fun g => (h g).1 (by rw [hy]; rfl))
    exact le_antisymm (order_le_of_coeff_ne_zero fun h1 => coeff_order_ne_zero hx ((h _).1 h1))
      (order_le_of_coeff_ne_zero fun h1 => coeff_order_ne_zero hy ((h _).2 h1))

section
variable {κ : Type u} [Field κ]

theorem norm_ringEquiv_eq_of_coeff_eq_zero_iff (T : RealHahnSeriesField κ ≃+* RealHahnSeriesField κ) (h : ∀ x g, (T x).coeff g = 0 ↔ x.coeff g = 0) (x : RealHahnSeriesField κ) :
    ‖T x‖ = ‖x‖ := by
  rw [RealHahnSeriesField.norm_def, RealHahnSeriesField.norm_def, order_eq_of_coeff_eq_zero_iff x (T x) (h x)]
  by_cases hx : x = 0
  · rw [if_pos hx, if_pos (by rw [hx, map_zero])]
  · rw [if_neg hx, if_neg (fun h1 => hx ((map_eq_zero_iff T T.injective).1 h1))]

theorem ne_zero_and_order_eq_of_norm_eq {x : RealHahnSeriesField κ} {g : ℝ} (hx : ‖x‖ = Real.exp (-g)) : x ≠ 0 ∧ x.order = g := by
  rw [RealHahnSeriesField.norm_def] at hx
  split_ifs at hx with h
  · exact absurd hx (Real.exp_pos _).ne
  · exact ⟨h, by have := Real.exp_injective hx; linarith⟩

noncomputable def mapRingEquiv (τ : κ ≃+* κ) : RealHahnSeriesField κ ≃+* RealHahnSeriesField κ where
  toFun := RealHahnSeriesField.map (τ : κ →+* κ)
  invFun := RealHahnSeriesField.map (τ.symm : κ →+* κ)
  left_inv x := RealHahnSeriesField.ext fun g => by simp
  right_inv x := RealHahnSeriesField.ext fun g => by simp
  map_mul' := map_mul _
  map_add' := map_add _

noncomputable def twistRingEquiv (χ : Multiplicative ℝ →* κˣ) : RealHahnSeriesField κ ≃+* RealHahnSeriesField κ where
  toFun := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.characterTwist χ
  invFun := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.characterTwist χ⁻¹
  left_inv x := HahnSeries.ext (funext fun g => by
    show ((χ⁻¹ (Multiplicative.ofAdd g) : κˣ) : κ) * ((χ (Multiplicative.ofAdd g) : κ) * (show HahnSeries ℝ κ from x).coeff g) = (show HahnSeries ℝ κ from x).coeff g
    rw [← mul_assoc, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])
  right_inv x := HahnSeries.ext (funext fun g => by
    show ((χ (Multiplicative.ofAdd g) : κˣ) : κ) * ((χ⁻¹ (Multiplicative.ofAdd g) : κ) * (show HahnSeries ℝ κ from x).coeff g) = (show HahnSeries ℝ κ from x).coeff g
    rw [← mul_assoc, MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul])
  map_mul' := map_mul _
  map_add' := map_add _

theorem twistRingEquiv_coeff (χ : Multiplicative ℝ →* κˣ) (x : RealHahnSeriesField κ) (g : ℝ) :
    (twistRingEquiv χ x).coeff g = (χ (Multiplicative.ofAdd g) : κ) * x.coeff g := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.coeff_characterTwist χ x g

theorem twistRingEquiv_symm_coeff (χ : Multiplicative ℝ →* κˣ) (x : RealHahnSeriesField κ) (g : ℝ) :
    ((twistRingEquiv χ).symm x).coeff g = (((χ (Multiplicative.ofAdd g))⁻¹ : κˣ) : κ) * x.coeff g := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.coeff_characterTwist χ⁻¹ x g

theorem norm_sub_lt_iff_order_eq_and_leadingCoeff_eq (x y : RealHahnSeriesField κ) (hx : x ≠ 0) : ‖y - x‖ < ‖x‖ ↔ y ≠ 0 ∧ y.order = x.order ∧ leadingCoeff y = leadingCoeff x := by
  rw [RealHahnSeriesField.norm_of_ne_zero hx, RealHahnSeriesField.norm_lt_exp_iff]
  constructor
  · intro h
    have heq : ∀ g ≤ x.order, y.coeff g = x.coeff g := fun g hg => by
      have := h g hg; rw [RealHahnSeriesField.coeff_sub, sub_eq_zero] at this; exact this
    have hy0 : y.coeff x.order ≠ 0 := by rw [heq _ le_rfl]; exact RealHahnSeriesField.coeff_order_ne_zero hx
    have hy : y ≠ 0 := fun h0 => hy0 (by rw [h0]; rfl)
    have hord : y.order = x.order := le_antisymm (RealHahnSeriesField.order_le_of_coeff_ne_zero hy0)
      ((RealHahnSeriesField.le_order_iff hy).2 fun d hd => by rw [heq d hd.le]; exact RealHahnSeriesField.coeff_eq_zero_of_lt_order hd)
    exact ⟨hy, hord, by rw [leadingCoeff_eq_coeff_order, leadingCoeff_eq_coeff_order, hord, heq _ le_rfl]⟩
  · rintro ⟨hy, hord, hl⟩ g hg
    rw [RealHahnSeriesField.coeff_sub, sub_eq_zero]
    rcases hg.lt_or_eq with hg | hg
    · rw [RealHahnSeriesField.coeff_eq_zero_of_lt_order hg, RealHahnSeriesField.coeff_eq_zero_of_lt_order (hord ▸ hg)]
    · rw [hg]; have := hl; rw [leadingCoeff_eq_coeff_order, leadingCoeff_eq_coeff_order, hord] at this; exact this

end

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
