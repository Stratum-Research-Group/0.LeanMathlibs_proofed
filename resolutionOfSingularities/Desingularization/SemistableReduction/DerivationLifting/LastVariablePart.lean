import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

section
variable {R : Type u} [CommRing R] {α : Type}

noncomputable def lastVariablePart (f : MvPowerSeries (α ⊕ Fin 1) R) : PowerSeries R :=
  PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single (Sum.inr 0) m) f

lemma coeff_lastVariablePart (f : MvPowerSeries (α ⊕ Fin 1) R) (m : ℕ) :
    PowerSeries.coeff m (lastVariablePart f) = MvPowerSeries.coeff (Finsupp.single (Sum.inr 0) m) f := by
  simp [lastVariablePart]

lemma lastVariablePart_mul (f g : MvPowerSeries (α ⊕ Fin 1) R) : lastVariablePart (f * g) = lastVariablePart f * lastVariablePart g := by
  classical
  ext m
  rw [coeff_lastVariablePart, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul, Finsupp.antidiagonal_single,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [coeff_lastVariablePart]

noncomputable def lastVariablePartHom : MvPowerSeries (α ⊕ Fin 1) R →+* PowerSeries R where
  toFun := lastVariablePart
  map_one' := by
    classical
    ext m
    rw [coeff_lastVariablePart, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    simp [Finsupp.single_eq_zero]
  map_mul' := lastVariablePart_mul
  map_zero' := by ext m; simp [coeff_lastVariablePart]
  map_add' := by intro f g; ext m; simp [coeff_lastVariablePart]

lemma coeff_lastVariablePartHom (f : MvPowerSeries (α ⊕ Fin 1) R) (m : ℕ) :
    PowerSeries.coeff m (lastVariablePartHom f) = MvPowerSeries.coeff (Finsupp.single (Sum.inr 0) m) f :=
  coeff_lastVariablePart f m

end

section
variable {p : ℕ} [hp : Fact p.Prime] {F R : Type u} [CommRing F] [CommRing R] [CharP R p]

instance instCharPPowerSeries : CharP (PowerSeries R) p :=
  charP_of_injective_ringHom (PowerSeries.C_injective (R := R)) p

theorem ringHom_ext_of_pBasis {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → F)
    (hdec : ∀ x : F, ∃ a : (ι → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (φ φ' : F →+* PowerSeries R)
    (h0 : ∀ x, PowerSeries.constantCoeff (φ x) = PowerSeries.constantCoeff (φ' x))
    (hu : ∀ m, φ (u m) = φ' (u m)) : φ = φ' := by
  have key : ∀ N : ℕ, ∀ x : F, (PowerSeries.X : PowerSeries R) ^ (p ^ N) ∣ φ x - φ' x := by
    intro N
    induction N with
    | zero => intro x; simp [PowerSeries.X_dvd_iff, h0]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hdec x
      rw [ha]
      have hmon : ∀ I : ι → Fin p, φ (∏ m, u m ^ (I m : ℕ)) = φ' (∏ m, u m ^ (I m : ℕ)) := by
        intro I; simp [map_prod, map_pow, hu]
      simp only [map_sum, map_mul, map_pow, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun I _ => ?_
      rw [hmon I, ← mul_sub, ← sub_pow_char]
      refine Dvd.dvd.mul_left ?_ _
      rw [pow_succ, pow_mul]
      exact pow_dvd_pow_of_dvd (ih (a I)) p
  ext x m
  have hm : m < p ^ m := Nat.lt_pow_self hp.out.one_lt
  have := (PowerSeries.X_pow_dvd_iff.1 (key m x)) m hm
  rw [map_sub, sub_eq_zero] at this
  exact this

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_coeff_mul_le {f g : PowerSeries F} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ A) (hg : ∀ k, ‖PowerSeries.coeff k g‖ ≤ B) (k : ℕ) :
    ‖PowerSeries.coeff k (f * g)‖ ≤ A * B := by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA

lemma norm_coeff_pow_le {f : PowerSeries F} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ A) (q k : ℕ) : ‖PowerSeries.coeff k (f ^ q)‖ ≤ A ^ q := by
  induction q generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le (pow_nonneg hA _) hA ih hf k

def ConstCoeffNormLeOneOtherCoeffNormLtOne (f : PowerSeries F) : Prop :=
  ‖PowerSeries.coeff 0 f‖ ≤ 1 ∧ ∀ k, 0 < k → ‖PowerSeries.coeff k f‖ < 1

lemma ConstCoeffNormLeOneOtherCoeffNormLtOne.norm_coeff_le_one {f : PowerSeries F} (h : ConstCoeffNormLeOneOtherCoeffNormLtOne f) (k : ℕ) : ‖PowerSeries.coeff k f‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h.1
  · exact (h.2 k hk).le

lemma constCoeffNormLeOneOtherCoeffNormLtOne_one : ConstCoeffNormLeOneOtherCoeffNormLtOne (1 : PowerSeries F) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [PowerSeries.coeff_one, if_neg hk.ne']
  simp

lemma ConstCoeffNormLeOneOtherCoeffNormLtOne.mul {f g : PowerSeries F} (hf : ConstCoeffNormLeOneOtherCoeffNormLtOne f) (hg : ConstCoeffNormLeOneOtherCoeffNormLtOne g) : ConstCoeffNormLeOneOtherCoeffNormLtOne (f * g) := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := norm_coeff_mul_le zero_le_one zero_le_one hf.norm_coeff_le_one hg.norm_coeff_le_one 0
    simpa using this
  · rw [PowerSeries.coeff_mul]
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.HasAntidiagonal.antidiagonal k) ⟨(0, k), by simp⟩
      (fun x => PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g)
    refine lt_of_le_of_lt hle ?_
    rw [norm_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · have h2 : 0 < i.2 := by omega
      calc ‖PowerSeries.coeff i.1 f‖ * ‖PowerSeries.coeff i.2 g‖ ≤ 1 * ‖PowerSeries.coeff i.2 g‖ :=
            mul_le_mul_of_nonneg_right (hf.norm_coeff_le_one _) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hg.2 _ h2
    · calc ‖PowerSeries.coeff i.1 f‖ * ‖PowerSeries.coeff i.2 g‖ ≤ ‖PowerSeries.coeff i.1 f‖ * 1 :=
            mul_le_mul_of_nonneg_left (hg.norm_coeff_le_one _) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hf.2 _ h1

lemma ConstCoeffNormLeOneOtherCoeffNormLtOne.pow {f : PowerSeries F} (hf : ConstCoeffNormLeOneOtherCoeffNormLtOne f) (q : ℕ) : ConstCoeffNormLeOneOtherCoeffNormLtOne (f ^ q) := by
  induction q with
  | zero => rw [pow_zero]; exact constCoeffNormLeOneOtherCoeffNormLtOne_one
  | succ q ih => rw [pow_succ]; exact ih.mul hf

lemma constCoeffNormLeOneOtherCoeffNormLtOne_prod {ι : Type} (s : Finset ι) (f : ι → PowerSeries F) (h : ∀ i ∈ s, ConstCoeffNormLeOneOtherCoeffNormLtOne (f i)) :
    ConstCoeffNormLeOneOtherCoeffNormLtOne (∏ i ∈ s, f i) :=
  Finset.prod_induction _ ConstCoeffNormLeOneOtherCoeffNormLtOne (fun _ _ ha hb => ha.mul hb) constCoeffNormLeOneOtherCoeffNormLtOne_one h

lemma norm_coeff_pow_le_of_lt {D : PowerSeries F} (hD : PowerSeries.constantCoeff D = 0) {n : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ∀ l, l < n → ‖PowerSeries.coeff l D‖ ≤ ρ) :
    ∀ q, 1 ≤ q → ∀ m, m + 1 < n + q → ‖PowerSeries.coeff m (D ^ q)‖ ≤ ρ ^ q := by
  have hord : ∀ q b, b < q → PowerSeries.coeff b (D ^ q) = 0 := by
    intro q b hb
    have h1 : (PowerSeries.X : PowerSeries F) ∣ D := PowerSeries.X_dvd_iff.2 hD
    exact PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd h1 q) b hb
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => intro m hm; rw [pow_one, pow_one]; exact hl m (by omega)
  | succ q hq ih =>
    intro m hm
    rw [pow_succ', PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ _) fun i hi => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rw [norm_mul, pow_succ']
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hD, norm_zero, zero_mul]
      exact mul_nonneg hρ (pow_nonneg hρ _)
    rcases lt_or_ge i.2 q with h2 | h2
    · rw [hord q i.2 h2, norm_zero, mul_zero]
      exact mul_nonneg hρ (pow_nonneg hρ _)
    exact mul_le_mul (hl _ (by omega)) (ih _ (by omega)) (norm_nonneg _) hρ

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [NormedField F] [IsUltrametricDist F] [CharP F p]

theorem norm_coeff_lt_norm_of_pBasis {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → F) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)
    (ψ : F →+* PowerSeries F) (h0 : ∀ x, PowerSeries.coeff 0 (ψ x) = x)
    (hle : ∀ x m, ‖PowerSeries.coeff m (ψ x)‖ ≤ ‖x‖)
    (hinv : ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (u i))‖ < 1) :
    ∀ n, 0 < n → ∀ x : F, x ≠ 0 → ‖PowerSeries.coeff n (ψ x)‖ < ‖x‖ := by
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := fun m => (hu.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 m
  have hgd : ∀ I : ι → Fin p, ConstCoeffNormLeOneOtherCoeffNormLtOne (ψ (∏ m, u m ^ (I m : ℕ))) := by
    intro I
    rw [map_prod]
    refine constCoeffNormLeOneOtherCoeffNormLtOne_prod _ _ fun m _ => ?_
    rw [map_pow]
    refine ConstCoeffNormLeOneOtherCoeffNormLtOne.pow ⟨?_, hinv m⟩ _
    rw [h0]; exact hu1 m
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn x hx
  obtain ⟨a, ha⟩ := hu.1 x
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have haI : ∀ I, ‖a I‖ ^ p ≤ ‖x‖ := fun I => by
    have := (hu.2 a I).1; rwa [← ha] at this
  have hterm : ∀ I, ‖PowerSeries.coeff n (ψ (∏ m, u m ^ (I m : ℕ)) * ψ (a I) ^ p)‖ < ‖x‖ := by
    intro I
    set M := ψ (∏ m, u m ^ (I m : ℕ))
    set A := ψ (a I)
    by_cases ha0 : a I = 0
    · have hA : A = 0 := by simp [A, ha0]
      rw [hA, zero_pow hp.out.ne_zero, mul_zero, map_zero, norm_zero]; exact hxpos
    have hapos : 0 < ‖a I‖ := norm_pos_iff.2 ha0
    set D := A - PowerSeries.C (a I) with hDdef
    have hD0 : PowerSeries.constantCoeff D = 0 := by
      rw [hDdef, map_sub, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        h0, sub_self]
    have hAD : A ^ p = PowerSeries.C (a I ^ p) + D ^ p := by
      have hA : A = PowerSeries.C (a I) + D := by rw [hDdef]; ring
      rw [hA, add_pow_char, ← map_pow]
    have hDl : ∀ l, 0 < l → PowerSeries.coeff l D = PowerSeries.coeff l A := by
      intro l hl; rw [hDdef, map_sub, PowerSeries.coeff_C, if_neg hl.ne', sub_zero]
    have hApn : ‖PowerSeries.coeff n (A ^ p)‖ < ‖a I‖ ^ p := by
      have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.2 hn⟩
      set ρ := (Finset.range n).sup' hne fun l => ‖PowerSeries.coeff l D‖ with hρdef
      have hρlt : ρ < ‖a I‖ := by
        rw [hρdef, Finset.sup'_lt_iff]
        intro l hl
        rw [Finset.mem_range] at hl
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hD0, norm_zero]; exact hapos
        · rw [hDl l hl0]; exact ih l hl hl0 _ ha0
      have hl : ∀ l, l < n → ‖PowerSeries.coeff l D‖ ≤ ρ := fun l hl =>
        Finset.le_sup' (fun l => ‖PowerSeries.coeff l D‖) (Finset.mem_range.2 hl)
      have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (hl 0 hn)
      have h2 := hp.out.two_le
      have := norm_coeff_pow_le_of_lt hD0 hρ0 hl p hp.out.one_lt.le n (by omega)
      rw [hAD, map_add, PowerSeries.coeff_C, if_neg hn.ne', zero_add]
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ hρlt hρ0 hp.out.ne_zero)
    have hAp : ∀ l, ‖PowerSeries.coeff l (A ^ p)‖ ≤ ‖x‖ := fun l =>
      (norm_coeff_pow_le (norm_nonneg _) (hle (a I)) p l).trans (haI I)
    rw [PowerSeries.coeff_mul]
    obtain ⟨i, hi, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩
      (fun y => PowerSeries.coeff y.1 M * PowerSeries.coeff y.2 (A ^ p))
    refine lt_of_le_of_lt hle' ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · have h2 : i.2 = n := by omega
      rw [h2]
      calc ‖PowerSeries.coeff i.1 M‖ * ‖PowerSeries.coeff n (A ^ p)‖
          ≤ 1 * ‖PowerSeries.coeff n (A ^ p)‖ :=
            mul_le_mul_of_nonneg_right ((hgd I).norm_coeff_le_one _) (norm_nonneg _)
        _ < ‖x‖ := by rw [one_mul]; exact lt_of_lt_of_le hApn (haI I)
    · calc ‖PowerSeries.coeff i.1 M‖ * ‖PowerSeries.coeff i.2 (A ^ p)‖
          ≤ ‖PowerSeries.coeff i.1 M‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left (hAp _) (norm_nonneg _)
        _ < ‖x‖ := mul_lt_of_lt_one_left hxpos ((hgd I).2 _ h1)
  have hx' : ψ x = ∑ I, ψ (∏ m, u m ^ (I m : ℕ)) * ψ (a I) ^ p := by
    conv_lhs => rw [ha]
    simp only [map_sum, map_mul, map_pow]
  rw [hx', map_sum]
  obtain ⟨I, -, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := (Finset.univ : Finset (ι → Fin p))) ⟨fun _ => ⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
    (fun I => PowerSeries.coeff n (ψ (∏ m, u m ^ (I m : ℕ)) * ψ (a I) ^ p))
  exact lt_of_le_of_lt hle' (hterm I)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
