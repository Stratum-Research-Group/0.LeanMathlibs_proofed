import LargeCharacteristic.WeightedCentre
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal

variable {σ k : Type*} [Field k]

def hasseDeriv (μ : σ →₀ ℕ) (g : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun α => (∏ s ∈ μ.support, ((α s + μ s).choose (μ s) : k)) * coeff (α + μ) g

theorem coeff_hasseDeriv (μ α : σ →₀ ℕ) (g : MvPowerSeries σ k) :
    coeff α (hasseDeriv μ g) =
      (∏ s ∈ μ.support, ((α s + μ s).choose (μ s) : k)) * coeff (α + μ) g :=
  rfl

theorem hasseDeriv_add (μ : σ →₀ ℕ) (f g : MvPowerSeries σ k) :
    hasseDeriv μ (f + g) = hasseDeriv μ f + hasseDeriv μ g := by
  ext α
  simp only [coeff_hasseDeriv, map_add, mul_add]

theorem hasseDeriv_smul (μ : σ →₀ ℕ) (c : k) (g : MvPowerSeries σ k) :
    hasseDeriv μ (c • g) = c • hasseDeriv μ g := by
  ext α
  simp only [coeff_hasseDeriv, map_smul, smul_eq_mul]
  ring

theorem constantCoeff_hasseDeriv (b : σ →₀ ℕ) (g : MvPowerSeries σ k) :
    constantCoeff (hasseDeriv b g) = coeff b g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hasseDeriv]
  simp

theorem isUnit_hasseDeriv {b : σ →₀ ℕ} {g : MvPowerSeries σ k} (h : coeff b g ≠ 0) :
    IsUnit (hasseDeriv b g) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_hasseDeriv]
  exact h.isUnit

private theorem hasseDeriv_prod_support (μ : σ →₀ ℕ) {T : Finset σ} (hT : μ.support ⊆ T)
    (f : σ → k) (hf : ∀ s, μ s = 0 → f s = 1) :
    ∏ s ∈ μ.support, f s = ∏ s ∈ T, f s :=
  Finset.prod_subset hT fun s _ hs => hf s (Finsupp.notMem_support_iff.1 hs)

theorem hasseDeriv_monomial [DecidableEq σ] (μ b : σ →₀ ℕ) :
    hasseDeriv μ (monomial b (1 : k)) =
      if μ ≤ b then
        (∏ s ∈ μ.support, ((b s).choose (μ s) : k)) • monomial (b - μ) (1 : k)
      else 0 := by
  ext α
  rw [coeff_hasseDeriv, coeff_monomial]
  by_cases hμ : μ ≤ b
  · rw [if_pos hμ, map_smul, coeff_monomial, smul_eq_mul]
    by_cases h1 : α + μ = b
    · rw [if_pos h1, if_pos (by rw [← h1, add_tsub_cancel_right])]
      subst h1
      simp only [Finsupp.coe_add, Pi.add_apply]
    · rw [if_neg h1, if_neg (show ¬(α = b - μ) from fun h => h1 (by rw [h, tsub_add_cancel_of_le hμ])), mul_zero,
        mul_zero]
  · rw [if_neg hμ, if_neg (show ¬(α + μ = b) from fun h1 => hμ (by rw [← h1]; exact le_add_self)), map_zero, mul_zero]

private theorem hasseDeriv_hasSubst :
    HasSubst (fun s => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) k)) := by
  classical
  refine ⟨fun s => ?_, fun d => ?_⟩
  · rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
    exact IsNilpotent.zero
  · have h1 : {s : σ | d = Finsupp.single (Sum.inl s) 1}.Subsingleton := by
      intro s hs t ht
      have hs' : d = Finsupp.single (Sum.inl s) 1 := hs
      have ht' : d = Finsupp.single (Sum.inl t) 1 := ht
      exact Sum.inl_injective ((Finsupp.single_left_inj one_ne_zero).1 (hs'.symm.trans ht'))
    have h2 : {s : σ | d = Finsupp.single (Sum.inr s) 1}.Subsingleton := by
      intro s hs t ht
      have hs' : d = Finsupp.single (Sum.inr s) 1 := hs
      have ht' : d = Finsupp.single (Sum.inr t) 1 := ht
      exact Sum.inr_injective ((Finsupp.single_left_inj one_ne_zero).1 (hs'.symm.trans ht'))
    refine (h1.finite.union h2.finite).subset fun s hs => ?_
    have hs' : coeff d (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) k) ≠ 0 := hs
    rw [map_add, coeff_X, coeff_X] at hs'
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hn
    rw [if_neg hn.1, if_neg hn.2, add_zero] at hs'
    exact hs' rfl

private theorem hasseDeriv_single_inl_le_iff (α μ : σ →₀ ℕ) (a : σ) :
    Finsupp.single (Sum.inl a) 1 ≤ Finsupp.sumElim α μ ↔ 1 ≤ α a := by
  rw [Finsupp.single_le_iff, Finsupp.sumElim_apply, Sum.elim_inl]

private theorem hasseDeriv_single_inr_le_iff (α μ : σ →₀ ℕ) (a : σ) :
    Finsupp.single (Sum.inr a) 1 ≤ Finsupp.sumElim α μ ↔ 1 ≤ μ a := by
  rw [Finsupp.single_le_iff, Finsupp.sumElim_apply, Sum.elim_inr]

private theorem hasseDeriv_sumElim_sub_inl [DecidableEq σ] (α μ : σ →₀ ℕ) (a : σ) :
    Finsupp.sumElim α μ - Finsupp.single (Sum.inl a) 1 =
      Finsupp.sumElim (α - Finsupp.single a 1) μ := by
  ext x
  rcases x with s | s
  · simp only [Finsupp.tsub_apply, Finsupp.sumElim_apply, Sum.elim_inl, Finsupp.single_apply,
      Sum.inl.injEq]
  · simp only [Finsupp.tsub_apply, Finsupp.sumElim_apply, Sum.elim_inr, Finsupp.single_apply,
      reduceCtorEq, if_false, tsub_zero]

private theorem hasseDeriv_sumElim_sub_inr [DecidableEq σ] (α μ : σ →₀ ℕ) (a : σ) :
    Finsupp.sumElim α μ - Finsupp.single (Sum.inr a) 1 =
      Finsupp.sumElim α (μ - Finsupp.single a 1) := by
  ext x
  rcases x with s | s
  · simp only [Finsupp.tsub_apply, Finsupp.sumElim_apply, Sum.elim_inl, Finsupp.single_apply,
      reduceCtorEq, if_false, tsub_zero]
  · simp only [Finsupp.tsub_apply, Finsupp.sumElim_apply, Sum.elim_inr, Finsupp.single_apply,
      Sum.inr.injEq]

private theorem hasseDeriv_pascal [DecidableEq σ] (d α μ : σ →₀ ℕ) (a : σ) :
    ((if 1 ≤ α a then
        (if α - Finsupp.single a 1 + μ = d then ∏ s ∈ μ.support, ((d s).choose (μ s) : k) else 0)
      else 0) +
      (if 1 ≤ μ a then
        (if α + (μ - Finsupp.single a 1) = d then
          ∏ s ∈ (μ - Finsupp.single a 1).support,
            ((d s).choose ((μ - Finsupp.single a 1 : σ →₀ ℕ) s) : k)
        else 0)
      else 0)) =
      if α + μ = d + Finsupp.single a 1 then
        ∏ s ∈ μ.support, (((d + Finsupp.single a 1 : σ →₀ ℕ) s).choose (μ s) : k)
      else 0 := by
  have E1 : 1 ≤ α a → (α - Finsupp.single a 1 + μ = d ↔ α + μ = d + Finsupp.single a 1) := by
    intro ha
    simp only [DFunLike.ext_iff, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    refine forall_congr' fun s => ?_
    split_ifs with hs
    · subst hs
      omega
    · omega
  have E2 : 1 ≤ μ a → (α + (μ - Finsupp.single a 1) = d ↔ α + μ = d + Finsupp.single a 1) := by
    intro ha
    simp only [DFunLike.ext_iff, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    refine forall_congr' fun s => ?_
    split_ifs with hs
    · subst hs
      omega
    · omega
  by_cases hE : α + μ = d + Finsupp.single a 1
  · rw [if_pos hE]
    have hEa : α a + μ a = d a + 1 := by
      have := DFunLike.congr_fun hE a
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
    have hA : (if 1 ≤ α a then
        (if α - Finsupp.single a 1 + μ = d then ∏ s ∈ μ.support, ((d s).choose (μ s) : k) else 0)
        else 0) = ∏ s ∈ μ.support, ((d s).choose (μ s) : k) := by
      by_cases ha : 1 ≤ α a
      · rw [if_pos ha, if_pos ((E1 ha).2 hE)]
      · rw [if_neg ha]
        exact (Finset.prod_eq_zero (i := a) (Finsupp.mem_support_iff.2 (by omega))
          (by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero])).symm
    rw [hA]
    by_cases hm : 1 ≤ μ a
    · rw [if_pos hm, if_pos ((E2 hm).2 hE)]
      have hsub : (μ - Finsupp.single a 1).support ⊆ μ.support := by
        intro s hs
        rw [Finsupp.mem_support_iff] at hs ⊢
        rw [Finsupp.tsub_apply] at hs
        omega
      have hC : ∏ s ∈ (μ - Finsupp.single a 1).support,
            ((d s).choose ((μ - Finsupp.single a 1 : σ →₀ ℕ) s) : k) =
          ∏ s ∈ μ.support, ((d s).choose ((μ - Finsupp.single a 1 : σ →₀ ℕ) s) : k) :=
        hasseDeriv_prod_support _ hsub _ fun s hs => by
          rw [hs, Nat.choose_zero_right, Nat.cast_one]
      have ha : a ∈ μ.support := Finsupp.mem_support_iff.2 (by omega)
      have hrest1 : ∏ s ∈ μ.support.erase a, ((d s).choose ((μ - Finsupp.single a 1 : σ →₀ ℕ) s) : k) =
          ∏ s ∈ μ.support.erase a, ((d s).choose (μ s) : k) :=
        Finset.prod_congr rfl fun s hs => by
          rw [Finsupp.tsub_apply, Finsupp.single_apply,
            if_neg (Ne.symm (Finset.ne_of_mem_erase hs)), tsub_zero]
      have hrest2 : ∏ s ∈ μ.support.erase a, (((d + Finsupp.single a 1 : σ →₀ ℕ) s).choose (μ s) : k) =
          ∏ s ∈ μ.support.erase a, ((d s).choose (μ s) : k) :=
        Finset.prod_congr rfl fun s hs => by
          rw [Finsupp.add_apply, Finsupp.single_apply,
            if_neg (Ne.symm (Finset.ne_of_mem_erase hs)), add_zero]
      rw [hC, ← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ ha,
        ← Finset.mul_prod_erase _ _ ha, hrest1, hrest2, ← add_mul]
      congr 1
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      obtain ⟨m, hm'⟩ : ∃ m, μ a = m + 1 := ⟨μ a - 1, by omega⟩
      rw [hm', Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.cast_add, add_comm]
    · rw [if_neg hm, add_zero]
      have hμa : μ a = 0 := by omega
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsa : s ≠ a := fun h => Finsupp.mem_support_iff.1 hs (h ▸ hμa)
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hsa), add_zero]
  · rw [if_neg hE]
    have hA : (if 1 ≤ α a then
        (if α - Finsupp.single a 1 + μ = d then ∏ s ∈ μ.support, ((d s).choose (μ s) : k) else 0)
        else 0) = 0 := by
      split_ifs with ha h <;> first | rfl | exact absurd ((E1 ha).1 h) hE
    have hB : (if 1 ≤ μ a then
        (if α + (μ - Finsupp.single a 1) = d then
          ∏ s ∈ (μ - Finsupp.single a 1).support,
            ((d s).choose ((μ - Finsupp.single a 1 : σ →₀ ℕ) s) : k)
        else 0)
        else 0) = 0 := by
      split_ifs with ha h <;> first | rfl | exact absurd ((E2 ha).1 h) hE
    rw [hA, hB, add_zero]

private theorem hasseDeriv_coeff_prod [DecidableEq σ] (d α μ : σ →₀ ℕ) :
    coeff (Finsupp.sumElim α μ)
        (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) k) ^ n) =
      if α + μ = d then ∏ s ∈ μ.support, ((d s).choose (μ s) : k) else 0 := by
  suffices h : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n → ∀ α μ : σ →₀ ℕ,
      coeff (Finsupp.sumElim α μ)
          (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) k) ^ n) =
        if α + μ = d then ∏ s ∈ μ.support, ((d s).choose (μ s) : k) else 0 from
    h _ d rfl α μ
  intro n
  induction n with
  | zero =>
    intro d hd α μ
    rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [Finsupp.prod_zero_index, coeff_one]
    have key : Finsupp.sumElim α μ = 0 ↔ α + μ = 0 := by
      constructor
      · intro h
        ext s
        have h1 := DFunLike.congr_fun h (Sum.inl s)
        have h2 := DFunLike.congr_fun h (Sum.inr s)
        simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr, Finsupp.coe_zero,
          Pi.zero_apply] at h1 h2
        simp [h1, h2]
      · intro h
        ext x
        rcases x with s | s
        · have h1 := DFunLike.congr_fun h s
          simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
          simp only [Finsupp.sumElim_apply, Sum.elim_inl, Finsupp.coe_zero, Pi.zero_apply]
          omega
        · have h1 := DFunLike.congr_fun h s
          simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
          simp only [Finsupp.sumElim_apply, Sum.elim_inr, Finsupp.coe_zero, Pi.zero_apply]
          omega
    by_cases h : α + μ = 0
    · rw [if_pos (key.2 h), if_pos h]
      have hμ : μ = 0 := by
        ext s
        have h1 := DFunLike.congr_fun h s
        simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hμ
      simp
    · rw [if_neg (fun h' => h (key.1 h')), if_neg h]
  | succ n ih =>
    intro d hd α μ
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    obtain ⟨a, ha⟩ : ∃ a, d a ≠ 0 := by
      by_contra h
      exact hd0 (Finsupp.ext fun s => by
        by_contra hs
        exact h ⟨s, hs⟩)
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + Finsupp.single a 1 := by
      refine ⟨d - Finsupp.single a 1, ?_⟩
      ext s
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    have hd' : d'.degree = n := by
      rw [map_add, Finsupp.degree_single] at hd
      omega
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index, pow_one, mul_add, map_add,
      X_def (Sum.inl a), X_def (Sum.inr a), coeff_mul_monomial, coeff_mul_monomial,
      hasseDeriv_sumElim_sub_inl, hasseDeriv_sumElim_sub_inr, ih d' hd' (α - Finsupp.single a 1) μ,
      ih d' hd' α (μ - Finsupp.single a 1), mul_one, mul_one]
    · simp only [hasseDeriv_single_inl_le_iff, hasseDeriv_single_inr_le_iff]
      convert hasseDeriv_pascal d' α μ a
    · exact pow_zero _

private theorem hasseDeriv_coeff_subst [DecidableEq σ] (α μ : σ →₀ ℕ) (g : MvPowerSeries σ k) :
    coeff (Finsupp.sumElim α μ)
        (subst (fun s => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) k)) g) =
      coeff α (hasseDeriv μ g) := by
  rw [coeff_subst hasseDeriv_hasSubst, finsum_eq_single _ (α + μ)]
  · rw [hasseDeriv_coeff_prod, if_pos rfl, coeff_hasseDeriv, smul_eq_mul, mul_comm]
    simp only [Finsupp.coe_add, Pi.add_apply]
  · intro d hd
    rw [hasseDeriv_coeff_prod, if_neg (fun h => hd h.symm), smul_zero]

theorem hasseDeriv_mul [DecidableEq σ] (μ : σ →₀ ℕ) (f g : MvPowerSeries σ k) :
    hasseDeriv μ (f * g) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, hasseDeriv x.1 f * hasseDeriv x.2 g := by
  ext α
  rw [← hasseDeriv_coeff_subst, subst_mul hasseDeriv_hasSubst, coeff_mul,
    ← Finsupp.image_sumElim_product_antidiagonal, Finset.sum_image]
  · rw [map_sum]
    simp only [coeff_mul]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨x, y⟩
    rcases q with ⟨z, w⟩
    simp only []
    rw [hasseDeriv_coeff_subst, hasseDeriv_coeff_subst]
  · rintro ⟨⟨x, y⟩, z, w⟩ - ⟨⟨x', y'⟩, z', w'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x = x' := Finsupp.ext fun s => by
      simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun h1 (Sum.inl s)
    have e2 : z = z' := Finsupp.ext fun s => by
      simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun h1 (Sum.inr s)
    have e3 : y = y' := Finsupp.ext fun s => by
      simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun h2 (Sum.inl s)
    have e4 : w = w' := Finsupp.ext fun s => by
      simpa [Finsupp.sumElim_apply] using DFunLike.congr_fun h2 (Sum.inr s)
    subst e1 e2 e3 e4
    rfl

private theorem hasseDeriv_choose_mul_choose (a m n : ℕ) :
    (a + m).choose m * (a + m + n).choose n = (m + n).choose m * (a + (m + n)).choose (m + n) := by
  have h := Nat.choose_mul (n := a + m + n) (k := m + n) (s := n) (Nat.le_add_left n m)
  rw [show a + m + n - n = a + m by omega, show m + n - n = m by omega] at h
  rw [Nat.choose_symm_add (a := m) (b := n), show a + (m + n) = a + m + n by omega,
    mul_comm ((m + n).choose n), h]
  ring

theorem hasseDeriv_hasseDeriv (μ ν : σ →₀ ℕ) (g : MvPowerSeries σ k) :
    hasseDeriv μ (hasseDeriv ν g) =
      (∏ s ∈ μ.support, ((μ s + ν s).choose (μ s) : k)) • hasseDeriv (μ + ν) g := by
  classical
  ext α
  simp only [coeff_hasseDeriv, map_smul, smul_eq_mul]
  rw [add_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [Finsupp.coe_add, Pi.add_apply]
  have e1 : ∏ s ∈ μ.support, ((α s + μ s).choose (μ s) : k) =
      ∏ s ∈ μ.support ∪ ν.support, ((α s + μ s).choose (μ s) : k) :=
    hasseDeriv_prod_support μ Finset.subset_union_left _ fun s hs => by simp [hs]
  have e2 : ∏ s ∈ ν.support, ((α s + μ s + ν s).choose (ν s) : k) =
      ∏ s ∈ μ.support ∪ ν.support, ((α s + μ s + ν s).choose (ν s) : k) :=
    hasseDeriv_prod_support ν Finset.subset_union_right _ fun s hs => by simp [hs]
  have e3 : ∏ s ∈ μ.support, ((μ s + ν s).choose (μ s) : k) =
      ∏ s ∈ μ.support ∪ ν.support, ((μ s + ν s).choose (μ s) : k) :=
    hasseDeriv_prod_support μ Finset.subset_union_left _ fun s hs => by simp [hs]
  have e4 : ∏ s ∈ (μ + ν).support, ((α s + (μ s + ν s)).choose (μ s + ν s) : k) =
      ∏ s ∈ μ.support ∪ ν.support, ((α s + (μ s + ν s)).choose (μ s + ν s) : k) :=
    hasseDeriv_prod_support (μ + ν) Finsupp.support_add _ fun s hs => by
      simp only [Finsupp.coe_add, Pi.add_apply] at hs
      simp [hs]
  rw [e1, e2, e3, e4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← Nat.cast_mul, ← Nat.cast_mul, hasseDeriv_choose_mul_choose]

theorem coeff_subst_add_eq_hasseDeriv [Finite σ] (α μ : σ →₀ ℕ) (g : MvPowerSeries σ k) :
    coeff (Finsupp.sumElim α μ)
        (subst (fun s => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) k)) g) =
      coeff α (hasseDeriv μ g) := by
  classical
  exact hasseDeriv_coeff_subst α μ g

theorem Centre.value_le_value_hasseDeriv_add [Fintype σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (μ : σ →₀ ℕ) (g : MvPowerSeries σ k) :
    (Centre.standard (k := k) w hw).value g ≤
      (Centre.standard (k := k) w hw).value (hasseDeriv μ g) +
        ENNReal.ofReal (exponentWeight w μ) := by
  classical
  have hφ : ∀ s, (AlgEquiv.refl : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k)
      ((Centre.standard (k := k) w hw).Y s) = X s := fun s => rfl
  have hw' : (Centre.standard (k := k) w hw).w = w := rfl
  have hnn : ∀ b : σ →₀ ℕ, 0 ≤ exponentWeight w b := fun b =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw s)
  rw [Centre.value_eq_iInf _ hφ, Centre.value_eq_iInf _ hφ, hw']
  simp only [AlgEquiv.coe_refl, id_eq]
  rw [ENNReal.iInf_add]
  refine le_iInf fun α => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hα => ?_
  have hne : coeff (α + μ) g ≠ 0 := by
    rw [coeff_hasseDeriv] at hα
    exact right_ne_zero_of_mul hα
  refine (iInf₂_le (α + μ) hne).trans (le_of_eq ?_)
  rw [exponentWeight_add, ENNReal.ofReal_add (hnn α) (hnn μ)]

end LargeCharacteristic

end
