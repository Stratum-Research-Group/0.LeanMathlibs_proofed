import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.Foundations.CentreIdeals

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

namespace HasseRing

section Ring

variable {σ R : Type*} [Fintype σ] [CommRing R]

theorem coeff_hasseDerivRing (μ e : σ →₀ ℕ) (g : MvPowerSeries σ R) :
    coeff e (hasseDerivRing μ g) =
      (∏ s, (((e s + μ s).choose (μ s) : ℕ) : R)) * coeff (e + μ) g :=
  rfl

theorem hasseDerivRing_add (μ : σ →₀ ℕ) (f g : MvPowerSeries σ R) :
    hasseDerivRing μ (f + g) = hasseDerivRing μ f + hasseDerivRing μ g := by
  ext e
  simp only [coeff_hasseDerivRing, map_add, mul_add]

theorem hasseDerivRing_sub (μ : σ →₀ ℕ) (f g : MvPowerSeries σ R) :
    hasseDerivRing μ (f - g) = hasseDerivRing μ f - hasseDerivRing μ g := by
  ext e
  simp only [coeff_hasseDerivRing, map_sub, mul_sub]

theorem hasseDerivRing_zero_right (μ : σ →₀ ℕ) :
    hasseDerivRing μ (0 : MvPowerSeries σ R) = 0 := by
  ext e
  simp only [coeff_hasseDerivRing, map_zero, mul_zero]

theorem hasseDerivRing_zero_left (g : MvPowerSeries σ R) : hasseDerivRing 0 g = g := by
  ext e
  simp [coeff_hasseDerivRing]

theorem map_hasseDerivRing {S : Type*} [CommRing S] (f : R →+* S) (μ : σ →₀ ℕ)
    (g : MvPowerSeries σ R) : map f (hasseDerivRing μ g) = hasseDerivRing μ (map f g) := by
  ext e
  simp only [coeff_map, coeff_hasseDerivRing, map_mul, map_prod, map_natCast]

theorem hasseDerivRing_eq_hasseDeriv {k : Type*} [Field k] (μ : σ →₀ ℕ)
    (g : MvPowerSeries σ k) : hasseDerivRing μ g = hasseDeriv μ g := by
  ext e
  rw [coeff_hasseDerivRing, coeff_hasseDeriv]
  congr 1
  symm
  exact Finset.prod_subset (Finset.subset_univ _) fun s _ hs => by
    rw [Finsupp.notMem_support_iff.1 hs, Nat.choose_zero_right, Nat.cast_one]

theorem map_injective_of_injective {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (map (σ := σ) f) := fun a b h => by
  ext e
  exact hf (by simpa only [coeff_map] using congrArg (coeff e) h)

theorem hasseDerivRing_mul [IsDomain R] [DecidableEq σ] (μ : σ →₀ ℕ) (f g : MvPowerSeries σ R) :
    hasseDerivRing μ (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ,
      hasseDerivRing x.1 f * hasseDerivRing x.2 g := by
  apply map_injective_of_injective (f := algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))
  rw [map_hasseDerivRing, map_mul, hasseDerivRing_eq_hasseDeriv, hasseDeriv_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, map_hasseDerivRing, map_hasseDerivRing, hasseDerivRing_eq_hasseDeriv,
    hasseDerivRing_eq_hasseDeriv]

theorem hasseDerivRing_C (μ : σ →₀ ℕ) (a : R) :
    hasseDerivRing μ (C a : MvPowerSeries σ R) = if μ = 0 then C a else 0 := by
  classical
  split_ifs with hμ
  · subst hμ
    exact hasseDerivRing_zero_left _
  · ext e
    rw [coeff_hasseDerivRing, coeff_C, if_neg, mul_zero, map_zero]
    intro h
    exact hμ (Finsupp.ext fun s => by
      have h' := DFunLike.congr_fun h s
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h' ⊢
      omega)

theorem hasseDerivRing_X [DecidableEq σ] (μ : σ →₀ ℕ) (j : σ) :
    hasseDerivRing μ (X j : MvPowerSeries σ R) =
      if μ = 0 then X j else if μ = Finsupp.single j 1 then 1 else 0 := by
  split_ifs with h0 h1
  · subst h0
    exact hasseDerivRing_zero_left _
  · subst h1
    ext e
    rw [coeff_hasseDerivRing, coeff_X, coeff_one]
    by_cases he : e = 0
    · subst he
      simp
    · rw [if_neg, if_neg he, mul_zero]
      intro h
      apply he
      exact Finsupp.ext fun s => by
        have h' := DFunLike.congr_fun h s
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h' ⊢
        omega
  · ext e
    rw [coeff_hasseDerivRing, coeff_X, map_zero, if_neg, mul_zero]
    intro h
    have hs : ∀ s, e s + μ s = (Finsupp.single j 1 : σ →₀ ℕ) s := fun s => by
      simpa only [Finsupp.coe_add, Pi.add_apply] using DFunLike.congr_fun h s
    by_cases hj : μ j = 0
    · exact h0 (Finsupp.ext fun s => by
        by_cases hsj : s = j
        · subst hsj
          simpa only [Finsupp.coe_zero, Pi.zero_apply] using hj
        · have h2 := hs s
          rw [Finsupp.single_apply, if_neg (fun h => hsj h.symm)] at h2
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega)
    · exact h1 (Finsupp.ext fun s => by
        by_cases hsj : s = j
        · subst hsj
          have h2 := hs s
          rw [Finsupp.single_eq_same] at h2 ⊢
          omega
        · have h2 := hs s
          rw [Finsupp.single_apply, if_neg (fun h => hsj h.symm)] at h2 ⊢
          omega)

end Ring

section Peel

variable {n : ℕ} {R : Type*} [CommRing R]

def peel (j : Fin n) (g : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun d => if ∀ i, i < j → d i = 0 then coeff (d + Finsupp.single j 1) g else 0

theorem coeff_peel (j : Fin n) (g : MvPowerSeries (Fin n) R) (d : Fin n →₀ ℕ) :
    coeff d (peel j g) =
      if ∀ i, i < j → d i = 0 then coeff (d + Finsupp.single j 1) g else 0 :=
  rfl

theorem eq_C_add_sum_X_mul_peel (g : MvPowerSeries (Fin n) R) :
    g = C (constantCoeff g) + ∑ j, X j * peel j g := by
  classical
  have hterm : ∀ (m : Fin n →₀ ℕ) (j : Fin n), coeff m (X j * peel j g) =
      if Finsupp.single j 1 ≤ m ∧ ∀ i, i < j → m i = 0 then coeff m g else 0 := by
    intro m j
    rw [X, coeff_monomial_mul, one_mul, coeff_peel]
    by_cases hj : Finsupp.single j 1 ≤ m
    · have hsub : ∀ i, i < j → (m - Finsupp.single j 1 : Fin n →₀ ℕ) i = m i := fun i hi => by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (fun h => (ne_of_lt hi) h.symm),
          Nat.sub_zero]
      rw [if_pos hj, tsub_add_cancel_of_le hj]
      by_cases hl : ∀ i, i < j → m i = 0
      · rw [if_pos (fun i hi => (hsub i hi).trans (hl i hi)), if_pos ⟨hj, hl⟩]
      · rw [if_neg (fun (h : ∀ i, i < j → (m - Finsupp.single j 1 : Fin n →₀ ℕ) i = 0) =>
            hl fun i hi => (hsub i hi).symm.trans (h i hi)),
          if_neg (fun h => hl h.2)]
    · rw [if_neg hj, if_neg (fun h => hj h.1)]
  ext m
  rw [map_add, map_sum, coeff_C]
  simp only [hterm m]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, Finset.sum_eq_zero, add_zero, coeff_zero_eq_constantCoeff_apply]
    intro j _
    rw [if_neg]
    rintro ⟨h, -⟩
    have h' := Finsupp.single_le_iff.1 h
    simp at h'
  · rw [if_neg hm, zero_add]
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
    have hj0m : m (m.support.min' hne) ≠ 0 := Finsupp.mem_support_iff.1 (m.support.min'_mem hne)
    have hlow : ∀ i, i < m.support.min' hne → m i = 0 := fun i hi => by
      by_contra h
      exact absurd (m.support.min'_le i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    rw [Finset.sum_eq_single (m.support.min' hne)]
    · rw [if_pos ⟨Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj0m), hlow⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have hjm : m j ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finsupp.single_le_iff.1 h1)
      have hle : m.support.min' hne ≤ j := m.support.min'_le j (Finsupp.mem_support_iff.2 hjm)
      exact hj0m (h2 _ (lt_of_le_of_ne hle (Ne.symm hj)))
    · intro h
      exact absurd (Finset.mem_univ _) h

end Peel

end HasseRing

end LimitLemma

end LargeCharacteristic

end
