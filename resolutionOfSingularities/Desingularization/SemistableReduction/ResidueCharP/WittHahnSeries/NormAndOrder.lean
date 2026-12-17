import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem coeffZero_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.CoeffZero.{u} :=
  fun p _ e he R _ _ _ _ g => by rw [(h p e he R).1]; rfl

theorem ordOne_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.OrdOne.{u} :=
  fun p _ e he R _ _ _ _ => by
    rw [(h p e he R).2]
    show (HahnSeries.single (0 : ℝ) (1 : R)).order = 0
    by_cases h1 : (1 : R) = 0
    · rw [h1, map_zero, HahnSeries.order_zero]
    · exact HahnSeries.order_single h1

theorem coeffOrderNeZero_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.CoeffOrderNeZero.{u} :=
  fun p _ e he R _ _ _ _ x hx => coeff_order_ne_zero_of_ne_zeroSeries (by rwa [(h p e he R).1] at hx)

theorem leOrdIff_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.LeOrdIff.{u} :=
  fun p _ e he R _ _ _ _ x g hx =>
    ⟨fun hg k hk => coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk hg), fun H => by
      by_contra hlt
      exact coeffOrderNeZero_of_zeroAndOneEqSingle h p e he R x hx (H _ (not_le.1 hlt))⟩

theorem ltOrdIff_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.LtOrdIff.{u} :=
  fun p _ e he R _ _ _ _ x g hx =>
    ⟨fun hg k hk => coeff_eq_zero_of_lt_order (lt_of_le_of_lt hk hg), fun H => by
      by_contra hlt
      exact coeffOrderNeZero_of_zeroAndOneEqSingle h p e he R x hx (H _ (not_lt.1 hlt))⟩

theorem normEqExpNegOrd : TeichmullerNormProperties.NormEqExpNegOrd.{u} :=
  fun p _ e _ κ _ _ _ _ x hx => by rw [NormedFieldModel.norm_def, if_neg hx]

theorem normLeExpIff_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormLeExpIff.{u} :=
  fun p _ e he κ _ _ _ _ x g => by
    by_cases hx : x = 0
    · subst hx
      rw [norm_zero]
      exact ⟨fun _ k _ => coeffZero_of_zeroAndOneEqSingle h p e he κ k, fun _ => (Real.exp_pos _).le⟩
    · rw [normEqExpNegOrd p e he κ x hx, Real.exp_le_exp, neg_le_neg_iff]
      exact leOrdIff_of_zeroAndOneEqSingle h p e he κ x g hx

theorem normLtExpIff_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormLtExpIff.{u} :=
  fun p _ e he κ _ _ _ _ x g => by
    by_cases hx : x = 0
    · subst hx
      rw [norm_zero]
      exact ⟨fun _ k _ => coeffZero_of_zeroAndOneEqSingle h p e he κ k, fun _ => Real.exp_pos _⟩
    · rw [normEqExpNegOrd p e he κ x hx, Real.exp_lt_exp, neg_lt_neg_iff]
      exact ltOrdIff_of_zeroAndOneEqSingle h p e he κ x g hx

theorem normLeOneIff_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormLeOneIff.{u} :=
  fun p _ e he κ _ _ _ _ x => by
    have := normLeExpIff_of_zeroAndOneEqSingle h p e he κ x 0
    rwa [neg_zero, Real.exp_zero] at this

theorem normLtOneIff_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormLtOneIff.{u} :=
  fun p _ e he κ _ _ _ _ x => by
    have := normLtExpIff_of_zeroAndOneEqSingle h p e he κ x 0
    rwa [neg_zero, Real.exp_zero] at this

theorem expNegLeNormOfCoeffNeZero_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.ExpNegLeNormOfCoeffNeZero.{u} :=
  fun p _ e he κ _ _ _ _ x g hg => by
    have hx : x ≠ 0 := fun h0 => hg (by rw [h0]; exact coeffZero_of_zeroAndOneEqSingle h p e he κ g)
    rw [normEqExpNegOrd p e he κ x hx, Real.exp_le_exp, neg_le_neg_iff]
    exact order_le_of_coeff_ne_zero hg

theorem normLeNormOfCoeffEqZeroImp_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormLeNormOfCoeffEqZeroImp.{u} :=
  fun p _ e he κ _ _ _ _ κ' _ _ _ _ x y H => by
    by_cases hx : x = 0
    · rw [hx, norm_zero]; exact norm_nonneg y
    · rw [normEqExpNegOrd p e he κ x hx]
      exact expNegLeNormOfCoeffNeZero_of_zeroAndOneEqSingle h p e he κ' y x.order
        (fun h0 => coeffOrderNeZero_of_zeroAndOneEqSingle h p e he κ x hx (H _ h0))

theorem normSingle_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormSingle.{u} :=
  fun p _ e he κ _ _ _ _ g a ha => by
    have hx : (single g a : TeichmullerSeries p e κ) ≠ 0 := fun h0 => ha (by
      have h1 : (single g a : TeichmullerSeries p e κ).coeff g = 0 := by
        rw [h0]; exact coeffZero_of_zeroAndOneEqSingle h p e he κ g
      rwa [coeff_single_same] at h1)
    have ho : (single g a : TeichmullerSeries p e κ).order = g := HahnSeries.order_single ha
    rw [normEqExpNegOrd p e he κ _ hx, ho]

theorem order_mul_and_leadingCoeff_mul (h : ZeroAndOneEqSingle.{u}) (hm : CoeffMulOfCoeffZeroBelow.{u}) (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (κ : Type u) [Field κ]
    [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x y : TeichmullerSeries p e κ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order ∧ (x * y).leadingCoeff = x.leadingCoeff * y.leadingCoeff := by
  have H : (∀ k < x.order + y.order, (x * y).coeff k = 0) ∧
      (x * y).coeff (x.order + y.order) = x.coeff x.order * y.coeff y.order :=
    hm p e he κ x y x.order y.order (fun k hk => coeff_eq_zero_of_lt_order hk)
      (fun k hk => coeff_eq_zero_of_lt_order hk)
  have hxl := coeffOrderNeZero_of_zeroAndOneEqSingle h p e he κ x hx
  have hyl := coeffOrderNeZero_of_zeroAndOneEqSingle h p e he κ y hy
  have hne : (x * y).coeff (x.order + y.order) ≠ 0 := by rw [H.2]; exact mul_ne_zero hxl hyl
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have ho : (x * y).order = x.order + y.order :=
    le_antisymm (order_le_of_coeff_ne_zero hne) ((leOrdIff_of_zeroAndOneEqSingle h p e he κ (x * y) _ hxy).2 H.1)
  refine ⟨ho, ?_⟩
  show (x * y).coeff (x * y).order = x.coeff x.order * y.coeff y.order
  rw [ho, H.2]

theorem ordMul_of_coeffMulOfCoeffZeroBelow (h : ZeroAndOneEqSingle.{u}) (hm : CoeffMulOfCoeffZeroBelow.{u}) : TeichmullerNormProperties.OrdMul.{u} :=
  fun p _ e he κ _ _ _ _ x y hx hy => (order_mul_and_leadingCoeff_mul h hm p e he κ x y hx hy).1

theorem lcMul_of_coeffMulOfCoeffZeroBelow (h : ZeroAndOneEqSingle.{u}) (hm : CoeffMulOfCoeffZeroBelow.{u}) : TeichmullerNormProperties.LcMul.{u} :=
  fun p _ e he κ _ _ _ _ x y => by
    have h0 : (0 : TeichmullerSeries p e κ).leadingCoeff = 0 := coeffZero_of_zeroAndOneEqSingle h p e he κ _
    by_cases hx : x = 0
    · rw [hx, zero_mul, h0, zero_mul]
    by_cases hy : y = 0
    · rw [hy, mul_zero, h0, mul_zero]
    exact (order_mul_and_leadingCoeff_mul h hm p e he κ x y hx hy).2

theorem norm_sub_lt_exp_neg_iff_coeff_eq (h : ZeroAndOneEqSingle.{u}) (hd : CoeffSubOfCoeffEqBelow.{u}) (hd' : CoeffEqBelowOfCoeffSubZeroBelow.{u}) (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (κ : Type u)
    [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x y : TeichmullerSeries p e κ) (l : ℝ) :
    ‖x - y‖ < Real.exp (-l) ↔ ∀ g ≤ l, x.coeff g = y.coeff g := by
  rw [normLtExpIff_of_zeroAndOneEqSingle h p e he κ (x - y) l]
  constructor
  · intro H
    have A : ∀ g < l, x.coeff g = y.coeff g := hd' p e he κ x y l (fun k hk => H k hk.le)
    intro g hg
    rcases lt_or_eq_of_le hg with hlt | rfl
    · exact A g hlt
    · have B : (x - y).coeff g = x.coeff g - y.coeff g := (hd p e he κ x y g A).2
      rw [H g le_rfl] at B
      exact (sub_eq_zero.1 B.symm)
  · intro H
    have B : (∀ k < l, (x - y).coeff k = 0) ∧ (x - y).coeff l = x.coeff l - y.coeff l :=
      hd p e he κ x y l (fun k hk => H k hk.le)
    intro g hg
    rcases lt_or_eq_of_le hg with hlt | rfl
    · exact B.1 g hlt
    · rw [B.2, H g le_rfl, sub_self]

theorem normSubLtNormIffOrdEqLcEq_of_coeffSubOfCoeffEqBelow (h : ZeroAndOneEqSingle.{u}) (hd : CoeffSubOfCoeffEqBelow.{u}) (hd' : CoeffEqBelowOfCoeffSubZeroBelow.{u}) : TeichmullerNormProperties.NormSubLtNormIffOrdEqLcEq.{u} :=
  fun p _ e he κ _ _ _ _ x y hx => by
    rw [normEqExpNegOrd p e he κ x hx, norm_sub_lt_exp_neg_iff_coeff_eq h hd hd' p e he κ y x x.order]
    have hxl := coeffOrderNeZero_of_zeroAndOneEqSingle h p e he κ x hx
    constructor
    · intro H
      have hyc : y.coeff x.order ≠ 0 := by rw [H _ le_rfl]; exact hxl
      have hy : y ≠ 0 := fun h0 => hyc (by rw [h0]; exact coeffZero_of_zeroAndOneEqSingle h p e he κ _)
      have ho : y.order = x.order := le_antisymm (order_le_of_coeff_ne_zero hyc)
        ((leOrdIff_of_zeroAndOneEqSingle h p e he κ y _ hy).2 fun k hk => by
          rw [H k hk.le]; exact coeff_eq_zero_of_lt_order hk)
      refine ⟨hy, ho, ?_⟩
      show y.coeff y.order = x.coeff x.order
      rw [ho, H _ le_rfl]
    · rintro ⟨_, ho, hl⟩ g hg
      rcases lt_or_eq_of_le hg with hlt | rfl
      · rw [coeff_eq_zero_of_lt_order hlt, coeff_eq_zero_of_lt_order (ho.symm ▸ hlt)]
      · have h3 : y.coeff y.order = x.coeff x.order := hl
        rwa [ho] at h3

theorem existsIsometricActionOfRingEquiv_of_mapIsRingHom (h : ZeroAndOneEqSingle.{u}) (h2 : MapIsRingHom.{u}) : TeichmullerNormProperties.ExistsIsometricActionOfRingEquiv.{u} :=
  fun p _ e he κ _ _ _ _ σ => by
    have H := h2 p e he κ κ (σ : κ →+* κ)
    refine ⟨{ toFun := map (σ : κ →+* κ), invFun := map (σ.symm : κ →+* κ),
              left_inv := fun x => ext fun g => by simp,
              right_inv := fun x => ext fun g => by simp,
              map_mul' := H.2.1, map_add' := H.1 }, fun x g => rfl, fun x => ?_, fun x => ?_⟩
    · show ‖map (σ : κ →+* κ) x‖ = ‖x‖
      refine le_antisymm (normLeNormOfCoeffEqZeroImp_of_zeroAndOneEqSingle h p e he κ κ _ _ fun g hg => ?_)
        (normLeNormOfCoeffEqZeroImp_of_zeroAndOneEqSingle h p e he κ κ _ _ fun g hg => ?_)
      · rw [coeff_map, hg, map_zero]
      · rw [coeff_map] at hg
        exact (map_eq_zero_iff (σ : κ →+* κ) σ.injective).1 hg
    · show map (σ : κ →+* κ) x = x ↔ _
      exact ⟨fun hx g => congrArg (fun z => TeichmullerSeries.coeff z g) hx, fun H => ext H⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
