import Desingularization.BoundedPowerSeries.NewtonInverse
import Desingularization.BoundedPowerSeries.SplitExponent

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.PolydiscAutomorphisms.SubstitutionInverse

lemma orderGE_pow {R : Type u} [CommRing R] {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : ℕ} {f : MvPowerSeries τ R} (hf : OrderGE a f) : ∀ e : ℕ, OrderGE (a * e) (f ^ e)
  | 0 => orderGE_zero_left _
  | e + 1 => by rw [pow_succ, Nat.mul_succ]; exact (orderGE_pow hf e).mul hf

lemma charP_mvPowerSeries {R : Type u} [CommRing R] {τ : Type} (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries τ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R)) C_injective p

theorem ringHom_eq_of_pBasis {p : ℕ} [Fact p.Prime] {E R : Type u} [Field E] [CommRing R] [CharP R p]
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (u : σ → E)
    (hu : ∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (φ ψ : E →+* MvPowerSeries τ R) (h0 : ∀ x, constantCoeff (φ x) = constantCoeff (ψ x))
    (hu' : ∀ m, φ (u m) = ψ (u m)) : φ = ψ := by
  have := charP_mvPowerSeries (τ := τ) (R := R) p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : ∀ d : ℕ, ∀ x, OrderGE (d + 1) (φ x - ψ x) := by
    intro d
    induction d with
    | zero => intro x; exact orderGE_one_of_constantCoeff_eq_zero (by rw [map_sub, h0, sub_self])
    | succ d ih =>
      intro x
      obtain ⟨a, ha⟩ := hu x
      have hprod : ∀ I : σ → Fin p, φ (∏ m, u m ^ (I m : ℕ)) = ψ (∏ m, u m ^ (I m : ℕ)) := by
        intro I; simp only [map_prod, map_pow, hu']
      have : φ x - ψ x = ∑ I, φ (∏ m, u m ^ (I m : ℕ)) * (φ (a I) - ψ (a I)) ^ p := by
        rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, hprod I, sub_pow_char, map_pow, map_pow, mul_sub]
      rw [this]
      refine OrderGE.sum _ fun I _ => ?_
      have h1 := (orderGE_zero_left (φ (∏ m, u m ^ (I m : ℕ)))).mul (orderGE_pow (ih (a I)) p)
      refine h1.mono ?_
      nlinarith
  refine RingHom.ext fun x => MvPowerSeries.ext fun K => ?_
  have := key K.degree x K (by omega)
  rwa [map_sub, sub_eq_zero] at this

theorem coeff_coeff_eq_prod_choose_mul_coeff_add {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] [CharP E p] {σ : Type} [Fintype σ]
    [DecidableEq σ] (u : σ → E)
    (hu : ∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (T : E →+* MvPowerSeries σ E) (hc : ∀ x, constantCoeff (T x) = x)
    (hgen : ∀ m, T (u m) = C (u m) + X m) (x : E) (J K : σ →₀ ℕ) :
    coeff K (T (coeff J (T x))) = (∏ s, ((J s + K s).choose (K s) : E)) * coeff (J + K) (T x) := by
  let φ : E →+* MvPowerSeries (σ ⊕ σ) E :=
    (substAlgHom (hasSubst_X_inl_add_X_inr (R := E) (σ := σ))).toRingHom.comp T
  let ψ : E →+* MvPowerSeries (σ ⊕ σ) E := uncurryRingHom.comp ((MvPowerSeries.map T).comp T)
  have hφ : ∀ y, φ y =
      subst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) E)) (T y) := by
    intro y
    show (substAlgHom (hasSubst_X_inl_add_X_inr (R := E) (σ := σ))) (T y) = _
    rw [coe_substAlgHom]
  have hψ : ∀ y, ψ y = uncurryRingHom (map T (T y)) := fun y => rfl
  have heq : φ = ψ := by
    refine ringHom_eq_of_pBasis (p := p) (R := E) u hu φ ψ ?_ ?_
    · intro y
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hφ, hψ,
        coeff_subst_X_inl_add_X_inr, coeff_uncurryRingHom]
      simp only [inlPart_zero, inrPart_zero, coeff_map, add_zero, Finsupp.coe_zero, Pi.zero_apply,
        Nat.choose_self, Nat.cast_one, Finset.prod_const_one, one_mul,
        coeff_zero_eq_constantCoeff_apply, hc]
    · intro m
      rw [hφ, hψ, hgen, subst_add hasSubst_X_inl_add_X_inr, subst_C, subst_X hasSubst_X_inl_add_X_inr, map_add, map_C,
        map_X, map_add, hgen, map_add, map_add, uncurryRingHom_C_C, uncurryRingHom_C_X, uncurryRingHom_X, add_assoc]
  have h := congrArg (fun F => coeff (Finsupp.sumElim K J) F) (congrArg (· x) heq)
  simp only [hφ, hψ, coeff_subst_X_inl_add_X_inr, coeff_uncurryRingHom, inlPart_sumElim, inrPart_sumElim, coeff_map] at h
  rw [← h, add_comm J K]
  congr 1
  exact Finset.prod_congr rfl fun s _ => by rw [add_comm]

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
