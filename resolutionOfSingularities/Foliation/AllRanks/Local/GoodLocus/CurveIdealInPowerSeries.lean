import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodAlongCurveReduction

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries

variable {K : Type u} [Field K] {n : ℕ}

noncomputable def curveRestrictionFamily (K : Type u) [Field K] (n : ℕ) : Option (Fin n) → PowerSeries K :=
  fun v => Option.elim v PowerSeries.X (fun _ => 0)

theorem hasSubst_curveRestrictionFamily : MvPowerSeries.HasSubst (curveRestrictionFamily K n) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun v => by
    cases v with
    | none => exact PowerSeries.constantCoeff_X
    | some i => simp [curveRestrictionFamily]

noncomputable def curveRestriction (K : Type u) [Field K] (n : ℕ) : MvPowerSeries (Option (Fin n)) K →ₐ[K] PowerSeries K :=
  MvPowerSeries.substAlgHom (hasSubst_curveRestrictionFamily (K := K) (n := n))

theorem curveRestriction_X_some (i : Fin n) : curveRestriction K n (X (some i)) = 0 := by
  rw [curveRestriction, MvPowerSeries.substAlgHom_X]; rfl

theorem curveRestriction_X_none : curveRestriction K n (X none) = PowerSeries.X := by
  rw [curveRestriction, MvPowerSeries.substAlgHom_X]; rfl

theorem coeff_curveRestriction (f : MvPowerSeries (Option (Fin n)) K) (e : ℕ) :
    PowerSeries.coeff e (curveRestriction K n f) = coeff (Finsupp.single none e) f := by
  classical
  rw [curveRestriction, MvPowerSeries.coe_substAlgHom, PowerSeries.coeff, MvPowerSeries.coeff_subst hasSubst_curveRestrictionFamily]
  rw [finsum_eq_single _ (Finsupp.single none e)]
  · simp [curveRestrictionFamily, Finsupp.prod_single_index, PowerSeries.coeff_X_pow]
  · intro d hd
    by_cases hx : ∃ i, d (some i) ≠ 0
    · obtain ⟨i, hi⟩ := hx
      have h0 : (d.prod fun s e => curveRestrictionFamily K n s ^ e) = 0 := by
        rw [Finsupp.prod]
        apply Finset.prod_eq_zero (i := some i) (Finsupp.mem_support_iff.2 hi)
        simp [curveRestrictionFamily, zero_pow hi]
      rw [h0]; simp
    · push_neg at hx
      have hd' : d = Finsupp.single none (d none) := by
        ext v; cases v with
        | none => simp
        | some i => simp [hx i]
      have hne : d none ≠ e := fun h => hd (by rw [hd', h])
      rw [hd']
      simp [curveRestrictionFamily, Finsupp.prod_single_index, PowerSeries.coeff_X_pow, Ne.symm hne]

theorem coeff_embedTVariable (g : PowerSeries K) (m : Option (Fin n) →₀ ℕ) :
    coeff m (embedTVariable K n g) = if m = Finsupp.single none (m none) then PowerSeries.coeff (m none) g else 0 := by
  classical
  rw [embedTVariable, PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_single]

theorem curveRestriction_embedTVariable (g : PowerSeries K) : curveRestriction K n (embedTVariable K n g) = g := by
  ext e
  rw [coeff_curveRestriction, coeff_embedTVariable]
  simp

theorem coeff_X_mul_eq_ite (s : Option (Fin n)) (φ : MvPowerSeries (Option (Fin n)) K) (m : Option (Fin n) →₀ ℕ) :
    coeff m (X s * φ) = if Finsupp.single s 1 ≤ m then coeff (m - Finsupp.single s 1) φ else 0 := by
  rw [X_def, coeff_monomial_mul, _root_.one_mul]

noncomputable def firstVariableQuotient (f : MvPowerSeries (Option (Fin n)) K) (i : Fin n) : MvPowerSeries (Option (Fin n)) K :=
  fun m => if (∀ l < i, m (some l) = 0) then coeff (m + Finsupp.single (some i) 1) f else 0

theorem coeff_firstVariableQuotient (f : MvPowerSeries (Option (Fin n)) K) (i : Fin n) (m : Option (Fin n) →₀ ℕ) :
    coeff m (firstVariableQuotient f i) = if (∀ l < i, m (some l) = 0) then coeff (m + Finsupp.single (some i) 1) f else 0 := rfl

theorem eq_embedTVariable_curveRestriction_add_sum (f : MvPowerSeries (Option (Fin n)) K) :
    f = embedTVariable K n (curveRestriction K n f) + ∑ i, X (some i) * firstVariableQuotient f i := by
  classical
  ext m
  rw [map_add, map_sum]
  simp only [coeff_X_mul_eq_ite, coeff_embedTVariable, coeff_curveRestriction, coeff_firstVariableQuotient]
  by_cases hx : ∀ i, m (some i) = 0
  · have hm : m = Finsupp.single none (m none) := by
      ext v; cases v with
      | none => simp
      | some i => simp [hx i]
    rw [if_pos hm, ← hm]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    rw [if_neg]
    intro hle
    have := hle (some i)
    simp [hx i] at this
  · push_neg at hx
    have hne : m ≠ Finsupp.single none (m none) := by
      obtain ⟨i, hi⟩ := hx
      intro h; apply hi; rw [h]; simp
    rw [if_neg hne, zero_add]
    let S := Finset.univ.filter (fun i : Fin n => m (some i) ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hx; exact ⟨i, by simp [S, hi]⟩
    set i0 := S.min' hS with hi0
    have hi0S : m (some i0) ≠ 0 := by
      have := S.min'_mem hS; simpa [S] using this
    have hmin : ∀ l < i0, m (some l) = 0 := by
      intro l hl
      by_contra h
      have : i0 ≤ l := S.min'_le l (by simp [S, h])
      exact absurd hl (not_lt.2 this)
    have hle0 : Finsupp.single (some i0) 1 ≤ m := by
      intro v
      by_cases hv : v = some i0
      · subst hv; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hv]
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hle0, if_pos, tsub_add_cancel_of_le hle0]
      intro l hl
      have hlv : some l ≠ some i0 := fun h => (ne_of_lt hl) (Option.some_injective _ h)
      simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hlv, hmin l hl]
    · intro i _ hi
      by_cases hle : Finsupp.single (some i) 1 ≤ m
      · rw [if_pos hle, if_neg]
        intro hall
        have hmi : m (some i) ≠ 0 := by
          have := hle (some i); simp at this; omega
        have hlt : i0 < i := lt_of_le_of_ne (S.min'_le i (by simp [S, hmi])) (Ne.symm hi)
        have := hall i0 hlt
        have hv : some i0 ≠ some i := fun h => (ne_of_lt hlt) (Option.some_injective _ h)
        simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hv] at this
        exact hi0S this
      · rw [if_neg hle]
    · intro h; exact absurd (Finset.mem_univ i0) h

theorem curveIdeal_le_ker_curveRestriction : curveIdeal K n ≤ RingHom.ker (curveRestriction K n) := by
  rw [curveIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact curveRestriction_X_some i

theorem mem_curveIdeal_iff_curveRestriction_eq_zero (f : MvPowerSeries (Option (Fin n)) K) : f ∈ curveIdeal K n ↔ curveRestriction K n f = 0 := by
  constructor
  · intro h; exact curveIdeal_le_ker_curveRestriction h
  · intro h
    rw [eq_embedTVariable_curveRestriction_add_sum f, h, map_zero, zero_add]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem curveIdeal_eq_ker_curveRestriction : curveIdeal K n = RingHom.ker (curveRestriction K n) := by
  ext f; rw [mem_curveIdeal_iff_curveRestriction_eq_zero]; rfl

instance curveIdeal_isPrime : (curveIdeal K n).IsPrime := by
  rw [curveIdeal_eq_ker_curveRestriction]; exact RingHom.ker_isPrime _

theorem eq_zero_of_embedTVariable_mem_curveIdeal {g : PowerSeries K} (h : embedTVariable K n g ∈ curveIdeal K n) : g = 0 := by
  rw [mem_curveIdeal_iff_curveRestriction_eq_zero, curveRestriction_embedTVariable] at h; exact h

theorem coeff_single_none_eq_zero_of_mem_curveIdeal {f : MvPowerSeries (Option (Fin n)) K} (hf : f ∈ curveIdeal K n) (e : ℕ) :
    coeff (Finsupp.single none e) f = 0 := by
  rw [← coeff_curveRestriction, (mem_curveIdeal_iff_curveRestriction_eq_zero f).1 hf]; simp

theorem coeff_linear_eq_zero_of_mem_curveIdeal_sq {f : MvPowerSeries (Option (Fin n)) K} (hf : f ∈ curveIdeal K n ^ 2) (i : Fin n) (e : ℕ) :
    coeff (Finsupp.single (some i) 1 + Finsupp.single none e) f = 0 := by
  classical
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp

    by_cases h1 : ∀ l, p.1 (some l) = 0
    · have : p.1 = Finsupp.single none (p.1 none) := by
        ext v; cases v with
        | none => simp
        | some l => simp [h1 l]
      rw [this, coeff_single_none_eq_zero_of_mem_curveIdeal ha, MulZeroClass.zero_mul]
    · push_neg at h1
      obtain ⟨l, hl⟩ := h1
      have h2 : ∀ l', p.2 (some l') = 0 := by
        intro l'
        have e1 : p.1 (some l) + p.2 (some l) = if i = l then 1 else 0 := by
          have := congrArg (fun q => q (some l)) hp
          simpa [Finsupp.single_apply] using this
        have e2 : p.1 (some l') + p.2 (some l') = if i = l' then 1 else 0 := by
          have := congrArg (fun q => q (some l')) hp
          simpa [Finsupp.single_apply] using this
        have hil : i = l := by
          by_contra h; rw [if_neg h] at e1; omega
        subst hil
        by_cases hll : i = l'
        · subst hll; rw [if_pos rfl] at e1; omega
        · rw [if_neg hll] at e2; omega
      have : p.2 = Finsupp.single none (p.2 none) := by
        ext v; cases v with
        | none => simp
        | some l' => simp [h2 l']
      rw [this, coeff_single_none_eq_zero_of_mem_curveIdeal hb, MulZeroClass.mul_zero]
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]

theorem mem_curveIdeal_of_sum_X_mul_mem_curveIdeal_sq (h : Fin n → MvPowerSeries (Option (Fin n)) K)
    (hs : ∑ i, X (some i) * h i ∈ curveIdeal K n ^ 2) (i : Fin n) : h i ∈ curveIdeal K n := by
  classical
  rw [mem_curveIdeal_iff_curveRestriction_eq_zero]
  ext e
  rw [coeff_curveRestriction, map_zero, ← coeff_linear_eq_zero_of_mem_curveIdeal_sq hs i e, map_sum]
  simp only [coeff_X_mul_eq_ite]
  rw [Finset.sum_eq_single i]
  · rw [if_pos]
    · congr 1; ext v; simp [Finsupp.tsub_apply]
    · intro v; by_cases hv : v = some i
      · subst hv; simp
      · simp [Finsupp.single_apply, Ne.symm hv]
  · intro l _ hl
    rw [if_neg]
    intro hle
    have := hle (some l)
    have hv : some i ≠ some l := fun h => hl (Option.some_injective _ h).symm
    simp [Finsupp.single_apply, hv] at this
  · intro h; exact absurd (Finset.mem_univ i) h

theorem mem_curveIdeal_sq_of_mul_mem_curveIdeal_sq {D f : MvPowerSeries (Option (Fin n)) K} (hD : D ∉ curveIdeal K n)
    (hDf : D * f ∈ curveIdeal K n ^ 2) : f ∈ curveIdeal K n ^ 2 := by
  have hD' : curveRestriction K n D ≠ 0 := fun h => hD ((mem_curveIdeal_iff_curveRestriction_eq_zero D).2 h)
  have hsq : curveIdeal K n ^ 2 ≤ curveIdeal K n := Ideal.pow_le_self two_ne_zero
  have h0 : curveRestriction K n f = 0 := by
    have := (mem_curveIdeal_iff_curveRestriction_eq_zero _).1 (hsq hDf)
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hD'
  have hf := eq_embedTVariable_curveRestriction_add_sum f
  rw [h0, map_zero, zero_add] at hf
  have hg : ∀ i, firstVariableQuotient f i ∈ curveIdeal K n := by
    intro i
    have hsum : ∑ i, X (some i) * (D * firstVariableQuotient f i) ∈ curveIdeal K n ^ 2 := by
      have : ∑ i, X (some i) * (D * firstVariableQuotient f i) = D * f := by
        conv_rhs => rw [hf]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact hDf
    have := (mem_curveIdeal_iff_curveRestriction_eq_zero _).1 (mem_curveIdeal_of_sum_X_mul_mem_curveIdeal_sq _ hsum i)
    rw [map_mul] at this
    exact (mem_curveIdeal_iff_curveRestriction_eq_zero _).2 ((mul_eq_zero.1 this).resolve_left hD')
  rw [hf, pow_two]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (hg i)

end Foliation.AllRanks.Local.GoodLocus
