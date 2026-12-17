import Foliation.AllRanks.Local.Slicing.SliceFlowUniqueness
import Foliation.Curves.GlobalStep.IteratedLeibnizRule
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u

open MvPowerSeries Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Exp

variable {k : Type*} [Field k] [CharZero k] {V : Type} [Fintype V] {κ : Type*} [Field κ] [Algebra k κ]
variable {W : Type*} [Fintype W] {κ₂ : Type*} [Field κ₂] [CharZero κ₂]
variable (Vh : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ))
  (ext : MvPowerSeries V κ →+* MvPowerSeries W κ₂) (s : MvPowerSeries W κ₂)

noncomputable def expSeriesTerm (f : MvPowerSeries V κ) (j : ℕ) : MvPowerSeries W κ₂ :=
  C ((Nat.factorial j : κ₂))⁻¹ * s ^ j * ext ((⇑Vh)^[j] f)

noncomputable def expFlow (f : MvPowerSeries V κ) : MvPowerSeries W κ₂ := adicSeriesSum (expSeriesTerm Vh ext s f)

variable {Vh ext s}

theorem expSeriesTerm_mem (hs : s ∈ varsIdeal W κ₂) (f : MvPowerSeries V κ) (j : ℕ) : expSeriesTerm Vh ext s f j ∈ varsIdeal W κ₂ ^ j :=
  Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hs j))

theorem iterate_derivation_add (D : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) (j : ℕ) (f g : MvPowerSeries V κ) :
    (⇑D)^[j] (f + g) = (⇑D)^[j] f + (⇑D)^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      map_add]

theorem iterate_derivation_zero (D : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) (j : ℕ) :
    (⇑D)^[j] (0 : MvPowerSeries V κ) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem iterate_derivation_eq_zero_of_eq_zero (D : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) {g : MvPowerSeries V κ} (hg : D g = 0)
    (j : ℕ) (hj : 1 ≤ j) : (⇑D)^[j] g = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply, hg, iterate_derivation_zero]

theorem iterate_derivation_mem_pow (D : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) (N j : ℕ) {f : MvPowerSeries V κ}
    (hf : f ∈ varsIdeal V κ ^ N) : (⇑D)^[j] f ∈ varsIdeal V κ ^ (N - j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos (N - j) with h0 | h0
    · rw [show N - (j + 1) = 0 by omega, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · have e : N - j = (N - (j + 1)) + 1 := by omega
      rw [e] at ih
      exact CodimOne.PowerSeries.derivationMapsPowSuccToPow k (MvPowerSeries V κ) D (varsIdeal V κ) _ _ ih

theorem expFlow_add (hs : s ∈ varsIdeal W κ₂) (f g : MvPowerSeries V κ) :
    expFlow Vh ext s (f + g) = expFlow Vh ext s f + expFlow Vh ext s g := by
  unfold expFlow
  rw [← adicSeriesSum_add']
  congr 1; funext j
  unfold expSeriesTerm; rw [iterate_derivation_add Vh, map_add]; ring

theorem expFlow_zero : expFlow Vh ext s 0 = 0 := by
  unfold expFlow
  have : expSeriesTerm Vh ext s 0 = fun _ => 0 := by
    funext j; unfold expSeriesTerm; rw [iterate_derivation_zero Vh, map_zero, MulZeroClass.mul_zero]
  rw [this, adicSeriesSum_zero]

theorem expFlow_of_eq_zero (hs : s ∈ varsIdeal W κ₂) {g : MvPowerSeries V κ} (hg : Vh g = 0) : expFlow Vh ext s g = ext g := by
  unfold expFlow
  rw [adicSeriesSum_eq_sum_of_eq_zero _ (expSeriesTerm_mem hs g) 1 (fun j hj => by
    unfold expSeriesTerm; rw [iterate_derivation_eq_zero_of_eq_zero Vh hg j hj, map_zero, MulZeroClass.mul_zero])]
  simp [expSeriesTerm]

theorem expFlow_one (hs : s ∈ varsIdeal W κ₂) : expFlow Vh ext s 1 = 1 := by
  rw [expFlow_of_eq_zero hs Vh.map_one_eq_zero, map_one]

theorem expFlow_of_derivation_eq_one (hs : s ∈ varsIdeal W κ₂) {u : MvPowerSeries V κ} (hu : Vh u = 1) : expFlow Vh ext s u = ext u + s := by
  unfold expFlow
  rw [adicSeriesSum_eq_sum_of_eq_zero _ (expSeriesTerm_mem hs u) 2 (fun j hj => by
    unfold expSeriesTerm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 2, by omega⟩
    rw [Function.iterate_succ_apply, hu, iterate_derivation_eq_zero_of_eq_zero Vh Vh.map_one_eq_zero (i + 1) (by omega), map_zero, MulZeroClass.mul_zero])]
  simp [expSeriesTerm, Finset.sum_range_succ, hu]

theorem expFlow_mul (hs : s ∈ varsIdeal W κ₂) (f g : MvPowerSeries V κ) :
    expFlow Vh ext s (f * g) = expFlow Vh ext s f * expFlow Vh ext s g := by
  unfold expFlow
  rw [adicSeriesSum_mul _ _ (expSeriesTerm_mem hs f) (expSeriesTerm_mem hs g)]
  congr 1; funext j
  unfold expSeriesTerm
  rw [Curves.GlobalStep.derivation_iterate_mul_eq_sum_antidiagonal, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  obtain ⟨i, l⟩ := ij
  simp only at hij ⊢
  subst hij
  rw [map_nsmul, nsmul_eq_mul, map_mul]
  have hc : ((Nat.factorial (i + l) : κ₂))⁻¹ * ((i + l).choose i : κ₂) =
      ((Nat.factorial i : κ₂))⁻¹ * ((Nat.factorial l : κ₂))⁻¹ := by
    have h := Nat.add_choose_mul_factorial_mul_factorial i l
    rw [Nat.choose_symm_add]
    have hi : (Nat.factorial i : κ₂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hl : (Nat.factorial l : κ₂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hil : (Nat.factorial (i + l) : κ₂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    exact_mod_cast h
  have hcC : C ((Nat.factorial (i + l) : κ₂))⁻¹ * ((i + l).choose i : MvPowerSeries W κ₂) =
      C ((Nat.factorial i : κ₂))⁻¹ * C ((Nat.factorial l : κ₂))⁻¹ := by
    rw [← map_natCast (C (σ := W) (R := κ₂)), ← map_mul, hc, map_mul]
  calc C ((Nat.factorial (i + l) : κ₂))⁻¹ * s ^ (i + l) *
        ((((i + l).choose i : ℕ) : MvPowerSeries W κ₂) * (ext ((⇑Vh)^[i] f) * ext ((⇑Vh)^[l] g)))
      = (C ((Nat.factorial (i + l) : κ₂))⁻¹ * ((i + l).choose i : MvPowerSeries W κ₂)) * s ^ (i + l) *
          (ext ((⇑Vh)^[i] f) * ext ((⇑Vh)^[l] g)) := by ring
    _ = _ := by rw [hcC, pow_add]; ring

theorem expFlow_mem_pow (hs : s ∈ varsIdeal W κ₂) (hext : ∀ (N : ℕ) f, f ∈ varsIdeal V κ ^ N → ext f ∈ varsIdeal W κ₂ ^ N) (N : ℕ)
    {f : MvPowerSeries V κ} (hf : f ∈ varsIdeal V κ ^ N) : expFlow Vh ext s f ∈ varsIdeal W κ₂ ^ N := by
  have ha : ∀ j, expSeriesTerm Vh ext s f j ∈ varsIdeal W κ₂ ^ N := by
    intro j
    rcases le_or_gt j N with h | h
    · have h1 := hext _ _ (iterate_derivation_mem_pow Vh N j hf)
      have h2 : s ^ j * ext ((⇑Vh)^[j] f) ∈ varsIdeal W κ₂ ^ (j + (N - j)) := by
        rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hs j) h1
      rw [show j + (N - j) = N by omega] at h2
      unfold expSeriesTerm; rw [_root_.mul_assoc]; exact Ideal.mul_mem_left _ _ h2
    · exact varsIdeal_pow_antitone h.le (expSeriesTerm_mem (Vh := Vh) (ext := ext) hs f j)
  have := adicSeriesSum_sub_partialSum_mem _ (expSeriesTerm_mem (Vh := Vh) (ext := ext) hs f) N
  have hsum : ∑ j ∈ Finset.range N, expSeriesTerm Vh ext s f j ∈ varsIdeal W κ₂ ^ N := Ideal.sum_mem _ (fun j _ => ha j)
  have h2 := add_mem this hsum
  rwa [sub_add_cancel] at h2

noncomputable def expFlowHom (Vh : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ))
    (ext : MvPowerSeries V κ →+* MvPowerSeries W κ₂) (hs : s ∈ varsIdeal W κ₂) : MvPowerSeries V κ →+* MvPowerSeries W κ₂ where
  toFun := expFlow Vh ext s
  map_one' := expFlow_one hs
  map_mul' := expFlow_mul hs
  map_zero' := expFlow_zero
  map_add' := expFlow_add hs

theorem expFlowHom_apply (hs : s ∈ varsIdeal W κ₂) (f : MvPowerSeries V κ) : expFlowHom Vh ext hs f = expFlow Vh ext s f := rfl

end Exp

end Foliation.AllRanks.Local.Slicing
