import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgClosedValuedExtension
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {R : Type u} [CommRing R] {σ : Type}

noncomputable abbrev sumExponentSplit {α β : Type} (d : (α ⊕ β) →₀ ℕ) : (α →₀ ℕ) × (β →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp d

lemma sumExponentSplit_add {α β : Type} (a b : (α ⊕ β) →₀ ℕ) : sumExponentSplit (a + b) = sumExponentSplit a + sumExponentSplit b :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_add a b

lemma sumExponentSplit_symm_apply {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) : sumExponentSplit (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_eq_sum_sumExponentSplit {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β] (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (sumExponentSplit d).1, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (sumExponentSplit d).2,
        h (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, b.1))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.2, b.2)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (((sumExponentSplit p.1).1, (sumExponentSplit p.2).1), ((sumExponentSplit p.1).2, (sumExponentSplit p.2).2)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1, x.2.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.2, x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    have := sumExponentSplit_add p1 p2
    rw [hp] at this
    exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show sumExponentSplit _ = sumExponentSplit d
    rw [sumExponentSplit_add, sumExponentSplit_symm_apply, sumExponentSplit_symm_apply]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def coeffInSecond (G : MvPowerSeries (σ ⊕ σ) R) (m : σ →₀ ℕ) : MvPowerSeries σ R :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, m)) G

theorem coeff_coeffInSecond (G : MvPowerSeries (σ ⊕ σ) R) (m d : σ →₀ ℕ) :
    coeff d (coeffInSecond G m) = coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, m)) G := rfl

theorem coeffInSecond_add (G H : MvPowerSeries (σ ⊕ σ) R) (m : σ →₀ ℕ) : coeffInSecond (G + H) m = coeffInSecond G m + coeffInSecond H m := by
  ext d; simp [coeff_coeffInSecond]

theorem coeffInSecond_mul [DecidableEq σ] (G H : MvPowerSeries (σ ⊕ σ) R) (m : σ →₀ ℕ) :
    coeffInSecond (G * H) m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeffInSecond G p.1 * coeffInSecond H p.2 := by
  ext d
  rw [coeff_coeffInSecond, coeff_mul, sum_antidiagonal_eq_sum_sumExponentSplit _ (fun a b => coeff a G * coeff b H), map_sum, sumExponentSplit_symm_apply]
  simp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_mul]
  rfl

end

section
variable {R : Type u} [CommRing R] {σ : Type}

theorem finsupp_prod_X_pow_eq_monomial (x : σ →₀ ℕ) : x.prod (fun i n => (X i : MvPowerSeries σ R) ^ n) = monomial x 1 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      X_pow_eq, monomial_mul_monomial, one_mul]

open Classical in
theorem finsupp_prod_zero_pow_mvPowerSeries (y : σ →₀ ℕ) :
    y.prod (fun _ n => (0 : MvPowerSeries σ R) ^ n) = if y = 0 then 1 else 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [if_neg hy]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hy
    exact Finset.prod_eq_zero hi (zero_pow (Finsupp.mem_support_iff.1 hi))

noncomputable def substSecondZero (σ : Type) (R : Type u) [CommRing R] : σ ⊕ σ → MvPowerSeries σ R :=
  Sum.elim (fun i => X i) (fun _ => 0)

theorem hasSubst_substSecondZero [Finite σ] : HasSubst (substSecondZero σ R) :=
  hasSubst_of_constantCoeff_zero fun s => by cases s <;> simp [substSecondZero]

open Classical in
theorem coeff_subst_substSecondZero [Finite σ] (G : MvPowerSeries (σ ⊕ σ) R) (e : σ →₀ ℕ) :
    coeff e (subst (substSecondZero σ R) G) = coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (e, 0)) G := by
  have hp : ∀ d : (σ ⊕ σ) →₀ ℕ, d.prod (fun s n => (substSecondZero σ R s) ^ n) =
      monomial (sumExponentSplit d).1 1 * (if (sumExponentSplit d).2 = 0 then 1 else 0) := by
    intro d
    conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
    show ((sumExponentSplit d).1.sumElim (sumExponentSplit d).2).prod _ = _
    rw [Finsupp.prod_sumElim]
    simp only [Function.comp_def, substSecondZero, Sum.elim_inl, Sum.elim_inr]
    rw [finsupp_prod_X_pow_eq_monomial, finsupp_prod_zero_pow_mvPowerSeries]
  rw [coeff_subst hasSubst_substSecondZero, finsum_eq_single _ (Finsupp.sumFinsuppEquivProdFinsupp.symm (e, 0))]
  · rw [hp, sumExponentSplit_symm_apply, if_pos rfl, mul_one, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rw [hp]
    by_cases h2 : (sumExponentSplit d).2 = 0
    · have h1 : (sumExponentSplit d).1 ≠ e := by
        intro h1; apply hd
        rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
        show Finsupp.sumFinsuppEquivProdFinsupp.symm (sumExponentSplit d) = _
        rw [← h1, ← h2]
      rw [if_pos h2, mul_one, coeff_monomial, if_neg (Ne.symm h1), smul_zero]
    · rw [if_neg h2, mul_zero, map_zero, smul_zero]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
