import Desingularization.SemistableReduction.PolydiscInvariance.AlgClosedValuedExtensions
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {R : Type u} [CommRing R] {σ : Type}

noncomputable abbrev splitSum {α β : Type} (d : (α ⊕ β) →₀ ℕ) : (α →₀ ℕ) × (β →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp d

lemma splitSum_add {α β : Type} (a b : (α ⊕ β) →₀ ℕ) : splitSum (a + b) = splitSum a + splitSum b :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_add a b

lemma splitSum_sumFinsuppEquivProdFinsupp_symm {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) : splitSum (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_eq_sum_antidiagonal_splitSum {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β] (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (splitSum d).1, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (splitSum d).2,
        h (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, b.1))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.2, b.2)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (((splitSum p.1).1, (splitSum p.2).1), ((splitSum p.1).2, (splitSum p.2).2)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1, x.2.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.2, x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    have := splitSum_add p1 p2
    rw [hp] at this
    exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitSum _ = splitSum d
    rw [splitSum_add, splitSum_sumFinsuppEquivProdFinsupp_symm, splitSum_sumFinsuppEquivProdFinsupp_symm]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def coeffInSecondBlock (G : MvPowerSeries (σ ⊕ σ) R) (m : σ →₀ ℕ) : MvPowerSeries σ R :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, m)) G

theorem coeff_coeffInSecondBlock (G : MvPowerSeries (σ ⊕ σ) R) (m d : σ →₀ ℕ) :
    coeff d (coeffInSecondBlock G m) = coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, m)) G := rfl

theorem coeffInSecondBlock_add (G H : MvPowerSeries (σ ⊕ σ) R) (m : σ →₀ ℕ) : coeffInSecondBlock (G + H) m = coeffInSecondBlock G m + coeffInSecondBlock H m := by
  ext d; simp [coeff_coeffInSecondBlock]

theorem coeffInSecondBlock_mul [DecidableEq σ] (G H : MvPowerSeries (σ ⊕ σ) R) (m : σ →₀ ℕ) :
    coeffInSecondBlock (G * H) m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeffInSecondBlock G p.1 * coeffInSecondBlock H p.2 := by
  ext d
  rw [coeff_coeffInSecondBlock, coeff_mul, sum_antidiagonal_eq_sum_antidiagonal_splitSum _ (fun a b => coeff a G * coeff b H), map_sum, splitSum_sumFinsuppEquivProdFinsupp_symm]
  simp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_mul]
  rfl

end

section
variable {R : Type u} [CommRing R] {σ : Type}

theorem prod_X_pow_eq_monomial (x : σ →₀ ℕ) : x.prod (fun i n => (X i : MvPowerSeries σ R) ^ n) = monomial x 1 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      X_pow_eq, monomial_mul_monomial, one_mul]

open Classical in
theorem prod_zero_pow_eq_ite (y : σ →₀ ℕ) :
    y.prod (fun _ n => (0 : MvPowerSeries σ R) ^ n) = if y = 0 then 1 else 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [if_neg hy]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hy
    exact Finset.prod_eq_zero hi (zero_pow (Finsupp.mem_support_iff.1 hi))

noncomputable def setSecondBlockZero (σ : Type) (R : Type u) [CommRing R] : σ ⊕ σ → MvPowerSeries σ R :=
  Sum.elim (fun i => X i) (fun _ => 0)

theorem hasSubst_setSecondBlockZero [Finite σ] : HasSubst (setSecondBlockZero σ R) :=
  hasSubst_of_constantCoeff_zero fun s => by cases s <;> simp [setSecondBlockZero]

open Classical in
theorem coeff_subst_setSecondBlockZero [Finite σ] (G : MvPowerSeries (σ ⊕ σ) R) (e : σ →₀ ℕ) :
    coeff e (subst (setSecondBlockZero σ R) G) = coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (e, 0)) G := by
  have hp : ∀ d : (σ ⊕ σ) →₀ ℕ, d.prod (fun s n => (setSecondBlockZero σ R s) ^ n) =
      monomial (splitSum d).1 1 * (if (splitSum d).2 = 0 then 1 else 0) := by
    intro d
    conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
    show ((splitSum d).1.sumElim (splitSum d).2).prod _ = _
    rw [Finsupp.prod_sumElim]
    simp only [Function.comp_def, setSecondBlockZero, Sum.elim_inl, Sum.elim_inr]
    rw [prod_X_pow_eq_monomial, prod_zero_pow_eq_ite]
  rw [coeff_subst hasSubst_setSecondBlockZero, finsum_eq_single _ (Finsupp.sumFinsuppEquivProdFinsupp.symm (e, 0))]
  · rw [hp, splitSum_sumFinsuppEquivProdFinsupp_symm, if_pos rfl, mul_one, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rw [hp]
    by_cases h2 : (splitSum d).2 = 0
    · have h1 : (splitSum d).1 ≠ e := by
        intro h1; apply hd
        rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
        show Finsupp.sumFinsuppEquivProdFinsupp.symm (splitSum d) = _
        rw [← h1, ← h2]
      rw [if_pos h2, mul_one, coeff_monomial, if_neg (Ne.symm h1), smul_zero]
    · rw [if_neg h2, mul_zero, map_zero, smul_zero]

end
end Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
