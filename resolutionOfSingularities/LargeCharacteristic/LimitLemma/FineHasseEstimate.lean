import LargeCharacteristic.WeightedInitialForm
import LargeCharacteristic.Foundations.Hasse
import LargeCharacteristic.LimitLemma.FineHasseSeries

noncomputable section

namespace LargeCharacteristic

namespace FineHasseEstimate

open MvPowerSeries
open scoped ENNReal

variable {σ F : Type*} [Fintype σ] [DecidableEq σ] [Field F]

def incl (g : MvPowerSeries σ F) : MvPowerSeries (Option σ) F :=
  (optionEquivLeft σ F).symm (PowerSeries.C g)

def coefMapPlus (θ : F →+* PowerSeries F) : MvPowerSeries σ F →+* MvPowerSeries (Option σ) F :=
  (optionEquivLeft σ F).symm.toRingEquiv.toRingHom.comp (FineHasseSeries.coefMap σ θ)

def weightPlus (w : σ → ℝ) (t : ℝ) : Option σ → ℝ := fun o => o.elim t w

section Filtration

private def WtGe (v : Option σ → ℝ) (c : ℝ) (f : MvPowerSeries (Option σ) F) : Prop :=
  ∀ e, coeff e f ≠ 0 → c ≤ exponentWeight v e

private def TruncGe (v : Option σ → ℝ) (c : ℝ) (m : ℕ) (f : MvPowerSeries (Option σ) F) : Prop :=
  ∀ e, e none < m → coeff e f ≠ 0 → c ≤ exponentWeight v e

private def TauDvd (m : ℕ) (f : MvPowerSeries (Option σ) F) : Prop :=
  ∀ e, e none < m → coeff e f = 0

variable {v : Option σ → ℝ}

private theorem wtGe_of_le {c c' : ℝ} {f : MvPowerSeries (Option σ) F} (h : WtGe v c f)
    (hc : c' ≤ c) : WtGe v c' f :=
  fun e he => hc.trans (h e he)

private theorem wtGe_of_nonpos (hv : ∀ o, 0 ≤ v o) {c : ℝ} (hc : c ≤ 0)
    (f : MvPowerSeries (Option σ) F) : WtGe v c f :=
  fun e _ => hc.trans (WeightedInitialForm.exponentWeight_nonneg hv e)

private theorem wtGe_zero (c : ℝ) : WtGe v c (0 : MvPowerSeries (Option σ) F) :=
  fun e he => absurd (by rw [map_zero]) he

private theorem truncGe_of_le {c c' : ℝ} {m m' : ℕ} {f : MvPowerSeries (Option σ) F}
    (h : TruncGe v c m f) (hc : c' ≤ c) (hm : m' ≤ m) : TruncGe v c' m' f :=
  fun e he hf => hc.trans (h e (lt_of_lt_of_le he hm) hf)

private theorem WtGe.truncGe {c : ℝ} {f : MvPowerSeries (Option σ) F} (h : WtGe v c f)
    (m : ℕ) : TruncGe v c m f :=
  fun e _ hf => h e hf

private theorem wtGe_of_forall {c : ℝ} {f : MvPowerSeries (Option σ) F}
    (h : ∀ m, TruncGe v c m f) : WtGe v c f :=
  fun e hf => h (e none + 1) e (Nat.lt_succ_self _) hf

private theorem truncGe_zero (c : ℝ) (m : ℕ) : TruncGe v c m (0 : MvPowerSeries (Option σ) F) :=
  (wtGe_zero c).truncGe m

private theorem truncGe_add {c : ℝ} {m : ℕ} {f g : MvPowerSeries (Option σ) F}
    (hf : TruncGe v c m f) (hg : TruncGe v c m g) : TruncGe v c m (f + g) := by
  intro e he hfg
  rw [map_add] at hfg
  by_cases h : coeff e f = 0
  · rw [h, zero_add] at hfg
    exact hg e he hfg
  · exact hf e he h

private theorem truncGe_neg {c : ℝ} {m : ℕ} {f : MvPowerSeries (Option σ) F}
    (hf : TruncGe v c m f) : TruncGe v c m (-f) := by
  intro e he h
  rw [map_neg, neg_ne_zero] at h
  exact hf e he h

private theorem truncGe_sub {c : ℝ} {m : ℕ} {f g : MvPowerSeries (Option σ) F}
    (hf : TruncGe v c m f) (hg : TruncGe v c m g) : TruncGe v c m (f - g) := by
  rw [sub_eq_add_neg]
  exact truncGe_add hf (truncGe_neg hg)

private theorem truncGe_sum {α : Type*} {c : ℝ} {m : ℕ} (s : Finset α)
    (f : α → MvPowerSeries (Option σ) F) (h : ∀ i ∈ s, TruncGe v c m (f i)) :
    TruncGe v c m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using truncGe_zero (F := F) (v := v) c m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact truncGe_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem wtGe_sum {α : Type*} {c : ℝ} (s : Finset α)
    (f : α → MvPowerSeries (Option σ) F) (h : ∀ i ∈ s, WtGe v c (f i)) :
    WtGe v c (∑ i ∈ s, f i) :=
  wtGe_of_forall fun m => truncGe_sum s f fun i hi => (h i hi).truncGe m

private theorem wtGe_units_smul {c : ℝ} {f : MvPowerSeries (Option σ) F} (h : WtGe v c f)
    (u : ℤˣ) : WtGe v c (u • f) := by
  intro e he
  apply h e
  intro h0
  apply he
  rw [Units.smul_def, map_zsmul, h0, smul_zero]

private theorem tauDvd_zero_left (f : MvPowerSeries (Option σ) F) : TauDvd 0 f :=
  fun _ he => absurd he (Nat.not_lt_zero _)

private theorem tauDvd_add {m : ℕ} {f g : MvPowerSeries (Option σ) F} (hf : TauDvd m f)
    (hg : TauDvd m g) : TauDvd m (f + g) := by
  intro e he
  rw [map_add, hf e he, hg e he, add_zero]

private theorem tauDvd_mul_right {m : ℕ} {f : MvPowerSeries (Option σ) F} (hf : TauDvd m f)
    (g : MvPowerSeries (Option σ) F) : TauDvd m (f * g) := by
  classical
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hsum : p.1 none + p.2 none = e none := by rw [← hp']; simp
  rw [hf _ (by omega), zero_mul]

private theorem tauDvd_mul_left {m : ℕ} {g : MvPowerSeries (Option σ) F} (hg : TauDvd m g)
    (f : MvPowerSeries (Option σ) F) : TauDvd m (f * g) := by
  rw [mul_comm]
  exact tauDvd_mul_right hg f

private theorem truncGe_mul {c c' : ℝ} {m m' k k' n : ℕ} {f g : MvPowerSeries (Option σ) F}
    (hf : TruncGe v c m f) (hf' : TauDvd k f) (hg : TruncGe v c' m' g) (hg' : TauDvd k' g)
    (hn : n ≤ m + k') (hn' : n ≤ m' + k) : TruncGe v (c + c') n (f * g) := by
  classical
  intro e he hfg
  rw [coeff_mul] at hfg
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfg
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have h1 : coeff p.1 f ≠ 0 := left_ne_zero_of_mul hpne
  have h2 : coeff p.2 g ≠ 0 := right_ne_zero_of_mul hpne
  have hk : k ≤ p.1 none := by
    by_contra h
    exact h1 (hf' _ (not_le.1 h))
  have hk' : k' ≤ p.2 none := by
    by_contra h
    exact h2 (hg' _ (not_le.1 h))
  have hsum : p.1 none + p.2 none = e none := by rw [← hp']; simp
  rw [← hp', exponentWeight_add]
  exact add_le_add (hf _ (by omega) h1) (hg _ (by omega) h2)

private theorem WtGe.mul_truncGe {c c' : ℝ} {m : ℕ} {f g : MvPowerSeries (Option σ) F}
    (hf : WtGe v c f) (hg : TruncGe v c' m g) : TruncGe v (c + c') m (f * g) :=
  truncGe_mul (hf.truncGe m) (tauDvd_zero_left f) hg (tauDvd_zero_left g) (by omega) (by omega)

private theorem TruncGe.mul_wtGe {c c' : ℝ} {m : ℕ} {f g : MvPowerSeries (Option σ) F}
    (hf : TruncGe v c m f) (hg : WtGe v c' g) : TruncGe v (c + c') m (f * g) :=
  truncGe_mul hf (tauDvd_zero_left f) (hg.truncGe m) (tauDvd_zero_left g) (by omega) (by omega)

private theorem wtGe_mul {c c' : ℝ} {f g : MvPowerSeries (Option σ) F} (hf : WtGe v c f)
    (hg : WtGe v c' g) : WtGe v (c + c') (f * g) :=
  wtGe_of_forall fun m => hf.mul_truncGe (hg.truncGe m)

private theorem wtGe_prod {α : Type*} (s : Finset α) (g : α → ℝ)
    (f : α → MvPowerSeries (Option σ) F) (h : ∀ i ∈ s, WtGe v (g i) (f i)) :
    WtGe v (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro e he
    simp only [Finset.prod_empty, Finset.sum_empty] at he ⊢
    rw [coeff_one] at he
    split_ifs at he with h0
    · rw [h0, exponentWeight_zero]
    · exact absurd rfl he
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact wtGe_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem wtGe_monomial (d : Option σ →₀ ℕ) :
    WtGe v (exponentWeight v d) (monomial d (1 : F)) := by
  classical
  intro e he
  rw [coeff_monomial] at he
  split_ifs at he with h
  · rw [h]
  · exact absurd rfl he

end Filtration

section Derivative

variable {v : Option σ → ℝ}

private theorem coeff_pd (o : Option σ) (α : Option σ →₀ ℕ) (g : MvPowerSeries (Option σ) F) :
    coeff α (hasseDeriv (Finsupp.single o 1) g) =
      ((α o + 1 : ℕ) : F) * coeff (α + Finsupp.single o 1) g := by
  rw [coeff_hasseDeriv, Finsupp.support_single _ one_ne_zero, Finset.prod_singleton,
    Finsupp.single_eq_same, Nat.choose_one_right]

private theorem hasseDeriv_zero_apply (g : MvPowerSeries (Option σ) F) : hasseDeriv 0 g = g := by
  ext α
  rw [coeff_hasseDeriv]
  simp

private theorem pd_mul (o : Option σ) (f g : MvPowerSeries (Option σ) F) :
    hasseDeriv (Finsupp.single o 1) (f * g) =
      hasseDeriv (Finsupp.single o 1) f * g + f * hasseDeriv (Finsupp.single o 1) g := by
  classical
  rw [hasseDeriv_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.sum_antidiagonal_succ, hasseDeriv_zero_apply, add_comm]

private theorem pd_X (o' o : Option σ) :
    hasseDeriv (Finsupp.single o' 1) (X o : MvPowerSeries (Option σ) F) =
      if o' = o then 1 else 0 := by
  classical
  ext α
  rw [coeff_pd, coeff_X]
  by_cases h : o' = o
  · rw [if_pos h, coeff_one]
    by_cases hα : α = 0
    · rw [hα, if_pos (by rw [zero_add, h]), if_pos rfl]
      simp
    · have h1 : ¬ (α + Finsupp.single o' 1 = Finsupp.single o 1) := by
        rw [h]
        exact fun h' => hα (add_eq_right.1 h')
      rw [if_neg h1, if_neg hα, mul_zero]
  · have h1 : ¬ (α + Finsupp.single o' 1 = Finsupp.single o 1) := fun h' => by
      have := DFunLike.congr_fun h' o'
      simp [h] at this
    rw [if_neg h1, if_neg h, mul_zero, map_zero]

private theorem pd_one (o : Option σ) :
    hasseDeriv (Finsupp.single o 1) (1 : MvPowerSeries (Option σ) F) = 0 := by
  classical
  ext α
  rw [coeff_pd, coeff_one, if_neg, mul_zero, map_zero]
  intro h
  have := DFunLike.congr_fun h o
  simp at this

private theorem wtGe_pd {c : ℝ} {g : MvPowerSeries (Option σ) F} (h : WtGe v c g) (o : Option σ) :
    WtGe v (c - v o) (hasseDeriv (Finsupp.single o 1) g) := by
  intro α hα
  rw [coeff_pd] at hα
  have := h _ (right_ne_zero_of_mul hα)
  rw [exponentWeight_add, exponentWeight_single] at this
  linarith

end Derivative

section Coefficients

private theorem coeff_symm_optionEquivLeft (q : PowerSeries (MvPowerSeries σ F))
    (e : Option σ →₀ ℕ) :
    coeff e ((optionEquivLeft σ F).symm q) = coeff e.some (PowerSeries.coeff (e none) q) := by
  have h := coeff_coeff_optionEquivLeft ((optionEquivLeft σ F).symm q) (e none) e.some
  rw [Finsupp.optionElim_some, AlgEquiv.apply_symm_apply] at h
  exact h.symm

private theorem coeff_coefMapPlus (θ : F →+* PowerSeries F) (g : MvPowerSeries σ F)
    (e : Option σ →₀ ℕ) :
    coeff e (coefMapPlus θ g) = PowerSeries.coeff (e none) (θ (coeff e.some g)) := by
  have : coefMapPlus θ g = (optionEquivLeft σ F).symm (FineHasseSeries.coefMap σ θ g) := rfl
  rw [this, coeff_symm_optionEquivLeft, FineHasseSeries.coeff_coeff_coefMap]

private theorem coeff_incl (g : MvPowerSeries σ F) (e : Option σ →₀ ℕ) :
    coeff e (incl g) = if e none = 0 then coeff e.some g else 0 := by
  rw [incl, coeff_symm_optionEquivLeft, PowerSeries.coeff_C]
  split_ifs <;> simp

private theorem exponentWeight_weightPlus (w : σ → ℝ) (t : ℝ) (e : Option σ →₀ ℕ) :
    exponentWeight (weightPlus w t) e = (e none : ℝ) * t + exponentWeight w e.some := by
  simp [exponentWeight, Fintype.sum_option, weightPlus]

end Coefficients

section Remainder

variable {v : Option σ → ℝ}

private def MonoClaim (v : Option σ → ℝ) (Δ : ℝ) (s : ℕ)
    (a : Option σ → MvPowerSeries (Option σ) F) (H : σ → MvPowerSeries (Option σ) F)
    (d : Option σ →₀ ℕ) : Prop :=
  TruncGe v (exponentWeight v d + Δ) s (subst a (monomial d (1 : F)) - monomial d 1) ∧
  TauDvd 1 (subst a (monomial d (1 : F)) - monomial d 1) ∧
  TruncGe v (exponentWeight v d + 2 * Δ) (s + 1)
    (subst a (monomial d (1 : F)) - monomial d 1 -
      ∑ j, hasseDeriv (Finsupp.single (some j) 1) (monomial d (1 : F)) * H j)

private theorem monoClaim_add {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : ℕ}
    {a : Option σ → MvPowerSeries (Option σ) F} (ha : HasSubst a)
    {H : σ → MvPowerSeries (Option σ) F} {d d' : Option σ →₀ ℕ}
    (h : MonoClaim v Δ s a H d) (h' : MonoClaim v Δ s a H d') :
    MonoClaim v Δ s a H (d + d') := by
  unfold MonoClaim at h h' ⊢
  obtain ⟨hD, hDT, hR⟩ := h
  obtain ⟨hD', hDT', hR'⟩ := h'
  have hx := wtGe_monomial (F := F) (v := v) d
  have hx' := wtGe_monomial (F := F) (v := v) d'
  have hmul : (monomial (d + d') (1 : F) : MvPowerSeries (Option σ) F) =
      monomial d 1 * monomial d' 1 := by
    rw [monomial_mul_monomial, one_mul]
  set x : MvPowerSeries (Option σ) F := monomial d 1 with hxdef
  set x' : MvPowerSeries (Option σ) F := monomial d' 1 with hx'def
  set D := subst a x - x with hDdef
  set D' := subst a x' - x' with hD'def
  set L := ∑ j, hasseDeriv (Finsupp.single (some j) 1) x * H j with hLdef
  set L' := ∑ j, hasseDeriv (Finsupp.single (some j) 1) x' * H j with hL'def
  have hsub : subst a (x * x') = subst a x * subst a x' := subst_mul ha _ _
  have hL : ∑ j, hasseDeriv (Finsupp.single (some j) 1) (x * x') * H j = L * x' + x * L' := by
    rw [hLdef, hL'def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_mul]
    ring
  have eD : subst a (x * x') - x * x' = D * x' + x * D' + D * D' := by
    rw [hsub, hDdef, hD'def]
    ring
  have eR : subst a (x * x') - x * x' -
      ∑ j, hasseDeriv (Finsupp.single (some j) 1) (x * x') * H j =
      (D - L) * x' + x * (D' - L') + D * D' := by
    rw [hsub, hL, hDdef, hD'def]
    ring
  have hw : exponentWeight v (d + d') = exponentWeight v d + exponentWeight v d' :=
    exponentWeight_add v d d'
  have hDD : TruncGe v (exponentWeight v d + Δ + (exponentWeight v d' + Δ)) (s + 1) (D * D') :=
    truncGe_mul hD hDT hD' hDT' (by omega) (by omega)
  rw [hmul]
  refine ⟨?_, ?_, ?_⟩
  · rw [eD]
    refine truncGe_add (truncGe_add ?_ ?_) ?_
    · exact truncGe_of_le (hD.mul_wtGe hx') (by rw [hw]; linarith) le_rfl
    · exact truncGe_of_le (hx.mul_truncGe hD') (by rw [hw]; linarith) le_rfl
    · exact truncGe_of_le hDD (by rw [hw]; linarith) (Nat.le_succ s)
  · rw [eD]
    exact tauDvd_add (tauDvd_add (tauDvd_mul_right hDT _) (tauDvd_mul_left hDT' _))
      (tauDvd_mul_right hDT _)
  · rw [eR]
    refine truncGe_add (truncGe_add ?_ ?_) ?_
    · exact truncGe_of_le (hR.mul_wtGe hx') (by rw [hw]; linarith) le_rfl
    · exact truncGe_of_le (hx.mul_truncGe hR') (by rw [hw]; linarith) le_rfl
    · exact truncGe_of_le hDD (by rw [hw]; linarith) le_rfl

private theorem monoClaim_zero {Δ : ℝ} {s : ℕ} {a : Option σ → MvPowerSeries (Option σ) F}
    (ha : HasSubst a) {H : σ → MvPowerSeries (Option σ) F} : MonoClaim v Δ s a H 0 := by
  unfold MonoClaim
  rw [monomial_zero_one, ← coe_substAlgHom ha, map_one, sub_self]
  simp only [pd_one, zero_mul, Finset.sum_const_zero, sub_zero]
  exact ⟨truncGe_zero _ _, fun _ _ => by rw [map_zero], truncGe_zero _ _⟩

private theorem monoClaim_single_one {Δ : ℝ} {s : ℕ}
    {a : Option σ → MvPowerSeries (Option σ) F} (ha : HasSubst a) (ha_none : a none = X none)
    {H : σ → MvPowerSeries (Option σ) F} (haH : ∀ j, a (some j) = X (some j) + H j)
    (hHS : ∀ j, TruncGe v (v (some j) + Δ) s (H j)) (hHT : ∀ j, TauDvd 1 (H j))
    (o : Option σ) : MonoClaim v Δ s a H (Finsupp.single o 1) := by
  classical
  unfold MonoClaim
  have hX : (monomial (Finsupp.single o 1) (1 : F) : MvPowerSeries (Option σ) F) = X o := rfl
  rw [hX, subst_X ha, exponentWeight_single]
  simp only [pd_X]
  cases o with
  | none =>
    rw [ha_none, sub_self]
    simp only [reduceCtorEq, if_false, zero_mul, Finset.sum_const_zero, sub_zero]
    exact ⟨truncGe_zero _ _, fun _ _ => by rw [map_zero], truncGe_zero _ _⟩
  | some i =>
    rw [haH i, add_sub_cancel_left]
    simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self]
    exact ⟨hHS i, hHT i, truncGe_zero _ _⟩

private theorem monoClaim_all {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : ℕ}
    {a : Option σ → MvPowerSeries (Option σ) F} (ha : HasSubst a) (ha_none : a none = X none)
    {H : σ → MvPowerSeries (Option σ) F} (haH : ∀ j, a (some j) = X (some j) + H j)
    (hHS : ∀ j, TruncGe v (v (some j) + Δ) s (H j)) (hHT : ∀ j, TauDvd 1 (H j))
    (d : Option σ →₀ ℕ) : MonoClaim v Δ s a H d := by
  induction d using Finsupp.induction_linear with
  | zero => exact monoClaim_zero ha
  | add d d' h h' => exact monoClaim_add hΔ ha h h'
  | single o n =>
    induction n with
    | zero =>
      rw [Finsupp.single_zero]
      exact monoClaim_zero ha
    | succ n ih =>
      rw [Finsupp.single_add]
      exact monoClaim_add hΔ ha ih (monoClaim_single_one ha ha_none haH hHS hHT o)

private theorem coeff_pd_mul_eq_sum (o : Option σ) (P H : MvPowerSeries (Option σ) F)
    (e : Option σ →₀ ℕ) (U : Finset (Option σ →₀ ℕ))
    (hU : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, p.1 + Finsupp.single o 1 ∈ U) :
    coeff e (hasseDeriv (Finsupp.single o 1) P * H) =
      ∑ d ∈ U, coeff d P * coeff e (hasseDeriv (Finsupp.single o 1) (monomial d (1 : F)) * H) := by
  classical
  simp only [coeff_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [coeff_pd, coeff_monomial]
  rw [Finset.sum_eq_single (p.1 + Finsupp.single o 1)]
  · rw [if_pos rfl]
    ring
  · intro d _ hd
    rw [if_neg (Ne.symm hd)]
    ring
  · intro h
    exact absurd (hU p hp) h

private theorem series_remainder {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : ℕ}
    {a : Option σ → MvPowerSeries (Option σ) F} (ha : HasSubst a) (ha_none : a none = X none)
    {H : σ → MvPowerSeries (Option σ) F} (haH : ∀ j, a (some j) = X (some j) + H j)
    (hHS : ∀ j, TruncGe v (v (some j) + Δ) s (H j)) (hHT : ∀ j, TauDvd 1 (H j))
    {c : ℝ} {P : MvPowerSeries (Option σ) F} (hP : WtGe v c P) :
    TruncGe v (c + 2 * Δ) (s + 1)
      (subst a P - P - ∑ j, hasseDeriv (Finsupp.single (some j) 1) P * H j) := by
  classical
  intro e he hne
  have hfin : (Function.support fun d : Option σ →₀ ℕ =>
      coeff d P • coeff e (d.prod fun o n => a o ^ n)).Finite := coeff_subst_finite ha P e
  set U : Finset (Option σ →₀ ℕ) := hfin.toFinset ∪ {e} ∪
    Finset.univ.biUnion (fun j : σ => (Finset.HasAntidiagonal.antidiagonal e).image
      (fun p => p.1 + Finsupp.single (some j) 1)) with hUdef
  have h1 : coeff e (subst a P) = ∑ d ∈ U, coeff d P * coeff e (subst a (monomial d (1 : F))) := by
    rw [coeff_subst ha, finsum_eq_finsetSum_of_support_subset _ (s := U) ?_]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [subst_monomial ha, map_one, one_mul, smul_eq_mul]
    · intro d hd
      exact Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_union_left _ (hfin.mem_toFinset.2 hd)))
  have h2 : coeff e P = ∑ d ∈ U, coeff d P * coeff e (monomial d (1 : F)) := by
    rw [Finset.sum_eq_single e]
    · rw [coeff_monomial, if_pos rfl, mul_one]
    · intro d _ hd
      rw [coeff_monomial, if_neg (Ne.symm hd), mul_zero]
    · intro h
      exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_singleton_self e))) h
  have h3 : ∀ j, coeff e (hasseDeriv (Finsupp.single (some j) 1) P * H j) =
      ∑ d ∈ U, coeff d P *
        coeff e (hasseDeriv (Finsupp.single (some j) 1) (monomial d (1 : F)) * H j) := by
    intro j
    refine coeff_pd_mul_eq_sum _ _ _ _ _ fun p hp => ?_
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨j, Finset.mem_univ j, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩)
  have key : coeff e (subst a P - P - ∑ j, hasseDeriv (Finsupp.single (some j) 1) P * H j) =
      ∑ d ∈ U, coeff d P * coeff e (subst a (monomial d (1 : F)) - monomial d 1 -
        ∑ j, hasseDeriv (Finsupp.single (some j) 1) (monomial d (1 : F)) * H j) := by
    rw [map_sub, map_sub, map_sum, h1, h2]
    simp only [map_sub, map_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, h3]
    congr 1
    exact Finset.sum_comm
  rw [key] at hne
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcd := hP d (left_ne_zero_of_mul hd)
  have hR := (monoClaim_all hΔ ha ha_none haH hHS hHT d).2.2 e he (right_ne_zero_of_mul hd)
  linarith

end Remainder

section Cofactor

variable {v : Option σ → ℝ}

private theorem wtGe_one : WtGe v 0 (1 : MvPowerSeries (Option σ) F) := by
  simpa [monomial_zero_one] using wtGe_monomial (F := F) (v := v) 0

private theorem adjugate_wtGe (N : Matrix σ σ (MvPowerSeries (Option σ) F)) (be w' : σ → ℝ)
    (hN : ∀ l j, WtGe v (be l - w' j) (N l j)) (j l : σ) :
    WtGe v (w' j - be l - (∑ s, w' s - ∑ s, be s)) (N.adjugate j l) := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine wtGe_sum _ _ fun π _ => wtGe_units_smul ?_ _
  by_cases hπ : π j = l
  · have hfac : ∀ i ∈ (Finset.univ : Finset σ),
        WtGe v (be (π i) - w' i - if i = j then be l - w' j else 0)
          (N.updateRow l (Pi.single j 1) (π i) i) := by
      intro i _
      rw [Matrix.updateRow_apply]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos (show π i = l by rw [hij]; exact hπ), hij, Pi.single_eq_same,
          show be (π j) - w' j - (be l - w' j) = 0 by rw [hπ]; ring]
        exact wtGe_one
      · have hπi : π i ≠ l := fun h => hij (π.injective (h.trans hπ.symm))
        rw [if_neg hπi, if_neg hij, sub_zero]
        exact hN _ _
    refine wtGe_of_le (wtGe_prod _ _ _ hfac) (le_of_eq ?_)
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Equiv.sum_comp π be]
    ring
  · have h0 : ∏ i, N.updateRow l (Pi.single j 1) (π i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (π.symm l)) ?_
      rw [Matrix.updateRow_apply, if_pos (π.apply_symm_apply l), Pi.single_apply, if_neg]
      intro h
      exact hπ (by rw [← h, π.apply_symm_apply])
    rw [h0]
    exact wtGe_zero _

private theorem isUnit_det_pd (θ : F →+* PowerSeries F)
    (hθ : ∀ c, PowerSeries.constantCoeff (θ c) = c) (G : σ → MvPowerSeries σ F)
    (hG : IsParameters G) :
    IsUnit (Matrix.of fun l j => hasseDeriv (Finsupp.single (some j) 1) (coefMapPlus θ (G l)) :
      Matrix σ σ (MvPowerSeries (Option σ) F)).det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have hL : (constantCoeff : MvPowerSeries (Option σ) F →+* F).mapMatrix
      (Matrix.of fun l j => hasseDeriv (Finsupp.single (some j) 1) (coefMapPlus θ (G l))) =
        Matrix.of fun l => linearPart (G l) := by
    ext l j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
      constantCoeff_hasseDeriv, coeff_coefMapPlus, Finsupp.some_single_some]
    simp [linearPart, hθ]
  rw [hL]
  exact (Matrix.isUnit_iff_isUnit_det _).1
    ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun l => linearPart (G l))).1
      hG.linearIndependent)

end Cofactor

theorem weightInf_sub_X_ge (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (t : ℝ) (be : σ → ℝ)
    (hbe0 : ∀ l, 0 ≤ be l) (hΔ : 0 ≤ ∑ s, w s - ∑ l, be l)
    (ht : 2 * (∑ s, w s - ∑ l, be l) ≤ t)
    (θ : F →+* PowerSeries F) (hθ : ∀ c, PowerSeries.constantCoeff (θ c) = c)
    (G : σ → MvPowerSeries σ F) (hG : IsParameters G)
    (hGw : ∀ l, ENNReal.ofReal (be l) ≤ WeightedInitialForm.weightInf w (G l))
    (a : Option σ → MvPowerSeries (Option σ) F) (ha_none : a none = X none)
    (ha_tau : ∀ j (e : Option σ →₀ ℕ), e none = 0 → coeff e (a (some j)) = coeff e (X (some j)))
    (ε : σ → MvPowerSeries (Option σ) F)
    (hε : ∀ l, ENNReal.ofReal (be l + 2 * (∑ s, w s - ∑ l, be l)) ≤
      WeightedInitialForm.weightInf (weightPlus w t) (ε l))
    (hrel : ∀ l, subst a (coefMapPlus θ (G l)) = incl (G l) + ε l) (j : σ) :
    ENNReal.ofReal (w j + (∑ s, w s - ∑ l, be l)) ≤
      WeightedInitialForm.weightInf (weightPlus w t) (a (some j) - X (some j)) := by
  classical
  set Δ := ∑ s, w s - ∑ l, be l with hΔdef
  set v : Option σ → ℝ := weightPlus w t with hvdef
  have ht0 : 0 ≤ t := by linarith
  have hv : ∀ o, 0 ≤ v o := by
    intro o
    cases o with
    | none => exact ht0
    | some j => exact hw j
  have hGr : ∀ l b, coeff b (G l) ≠ 0 → be l ≤ exponentWeight w b := fun l b hb =>
    (ENNReal.ofReal_le_ofReal_iff (WeightedInitialForm.exponentWeight_nonneg hw b)).1
      ((hGw l).trans (iInf₂_le b hb))
  have hεW : ∀ l, WtGe v (be l + 2 * Δ) (ε l) := fun l e he =>
    (ENNReal.ofReal_le_ofReal_iff (WeightedInitialForm.exponentWeight_nonneg hv e)).1
      ((hε l).trans (iInf₂_le e he))
  set H : σ → MvPowerSeries (Option σ) F := fun j => a (some j) - X (some j) with hHdef
  have haH : ∀ j, a (some j) = X (some j) + H j := fun j => by simp [H]
  have hHT : ∀ j, TauDvd 1 (H j) := by
    intro j e he
    have h0 : e none = 0 := by omega
    simp only [H, map_sub, ha_tau j e h0, sub_self]
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero fun o => by
    cases o with
    | none => rw [ha_none, constantCoeff_X]
    | some j =>
      rw [← coeff_zero_eq_constantCoeff_apply, ha_tau j 0 rfl, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_X]
  set P : σ → MvPowerSeries (Option σ) F := fun l => coefMapPlus θ (G l) with hPdef
  have hP : ∀ l, WtGe v (be l) (P l) := by
    intro l e he
    simp only [P, coeff_coefMapPlus] at he
    have hg : coeff e.some (G l) ≠ 0 := fun h => he (by rw [h, map_zero, map_zero])
    rw [hvdef, exponentWeight_weightPlus]
    have h1 := hGr l _ hg
    have h2 : 0 ≤ (e none : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
    linarith
  have hPi : ∀ l, WtGe v (be l + 2 * Δ) (P l - incl (G l)) := by
    intro l e he
    rw [map_sub, coeff_incl] at he
    simp only [P, coeff_coefMapPlus] at he
    rw [hvdef, exponentWeight_weightPlus]
    by_cases h0 : e none = 0
    · exfalso
      rw [if_pos h0, h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ, sub_self] at he
      exact he rfl
    · rw [if_neg h0, sub_zero] at he
      have hg : coeff e.some (G l) ≠ 0 := fun h => he (by rw [h, map_zero, map_zero])
      have h1 := hGr l _ hg
      have h2 : (1 : ℝ) ≤ e none := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have h3 : t ≤ (e none : ℝ) * t := le_mul_of_one_le_left ht0 h2
      linarith
  set N : Matrix σ σ (MvPowerSeries (Option σ) F) :=
    Matrix.of fun l j => hasseDeriv (Finsupp.single (some j) 1) (P l) with hNdef
  have hNlj : ∀ l j, N l j = hasseDeriv (Finsupp.single (some j) 1) (P l) := fun _ _ => rfl
  have hN : ∀ l j, WtGe v (be l - w j) (N l j) := fun l j => wtGe_pd (hP l) (some j)
  have hdet : IsUnit N.det := isUnit_det_pd θ hθ G hG
  have hadj : ∀ j l, WtGe v (w j - be l - Δ) (N.adjugate j l) := fun j l =>
    adjugate_wtGe N be w hN j l
  have step : ∀ n : ℕ, (∀ j, TruncGe v (w j + Δ) (n + 1) (H j)) →
      ∀ j, TruncGe v (w j + Δ) (n + 1 + 1) (H j) := by
    intro n hn
    have hV : ∀ l, TruncGe v (be l + 2 * Δ) (n + 1 + 1) (∑ j, N l j * H j) := by
      intro l
      have hR := series_remainder hΔ ha ha_none haH hn hHT (hP l)
      have hr : subst a (P l) = incl (G l) + ε l := hrel l
      have e1 : ∑ j, N l j * H j = ε l - (P l - incl (G l)) -
          (subst a (P l) - P l - ∑ j, hasseDeriv (Finsupp.single (some j) 1) (P l) * H j) := by
        rw [hr]
        simp only [hNlj]
        ring
      rw [e1]
      exact truncGe_sub (truncGe_sub ((hεW l).truncGe _) ((hPi l).truncGe _)) hR
    intro j
    have hmv : ∑ l, N.adjugate j l * ∑ j', N l j' * H j' = N.det * H j := by
      have h1 : ∀ j', ∑ l, N.adjugate j l * N l j' = (N.adjugate * N) j j' :=
        fun j' => (Matrix.mul_apply).symm
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h1, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have hdH : TruncGe v (w j + Δ) (n + 1 + 1) (N.det * H j) := by
      rw [← hmv]
      refine truncGe_sum _ _ fun l _ => ?_
      exact truncGe_of_le ((hadj j l).mul_truncGe (hV l)) (le_of_eq (by ring)) le_rfl
    obtain ⟨u, hu⟩ := hdet
    have hHj : H j = ↑u⁻¹ * (N.det * H j) := by rw [← hu, Units.inv_mul_cancel_left]
    rw [hHj]
    exact truncGe_of_le ((wtGe_of_nonpos hv le_rfl _).mul_truncGe hdH) (le_of_eq (by ring)) le_rfl
  have hall : ∀ n : ℕ, ∀ j, TruncGe v (w j + Δ) (n + 1) (H j) := by
    intro n
    induction n with
    | zero => exact fun j e he hne => absurd (hHT j e he) hne
    | succ n ih => exact step n ih
  have hWH : WtGe v (w j + Δ) (H j) :=
    wtGe_of_forall fun m => truncGe_of_le (hall m j) le_rfl (Nat.le_succ m)
  unfold WeightedInitialForm.weightInf
  exact le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal (hWH b hb)

end FineHasseEstimate

end LargeCharacteristic

end
