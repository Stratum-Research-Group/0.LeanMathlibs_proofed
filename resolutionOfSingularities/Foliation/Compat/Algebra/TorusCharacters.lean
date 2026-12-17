import Foliation.Compat.Algebra.LogCharts
open scoped BigOperators
namespace Foliation.Compat.Algebra
universe u
section
variable {k : Type u} [Field k]
def torusCharacter {j : ℕ} (t : Fin j → kˣ) (l : Fin j → ℤ) : k := ((∏ i, t i ^ l i : kˣ) : k)
theorem torusCharacter_one {j : ℕ} (l : Fin j → ℤ) : torusCharacter (1 : Fin j → kˣ) l = 1 := by
  simp [torusCharacter]
theorem torusCharacter_mul {j : ℕ} (t u : Fin j → kˣ) (l : Fin j → ℤ) : torusCharacter (t * u) l = torusCharacter t l * torusCharacter u l := by
  unfold torusCharacter
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, mul_zpow]
theorem torusCharacter_ne_zero {j : ℕ} (t : Fin j → kˣ) (l : Fin j → ℤ) : torusCharacter t l ≠ 0 := by
  exact Units.ne_zero _
theorem exists_units_zpow_ne_one [Infinite k] {d : ℤ} (hd : d ≠ 0) : ∃ x : kˣ, x ^ d ≠ 1 := by
  classical
  have hn0 : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
    (insert (0 : k) (Polynomial.nthRoots d.natAbs (1 : k)).toFinset)
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Finset.mem_insert_self _ _)
  have hxn : x ^ d.natAbs ≠ 1 := fun h =>
    hx (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn0).mpr h)))
  refine ⟨Units.mk0 x hx0, fun h => hxn ?_⟩
  have h1 : (Units.mk0 x hx0) ^ d.natAbs = 1 := by
    rcases Int.natAbs_eq d with hd' | hd'
    · rw [hd', zpow_natCast] at h
      exact h
    · rw [hd', zpow_neg, zpow_natCast, inv_eq_one] at h
      exact h
  have h2 := congrArg Units.val h1
  simpa using h2
theorem exists_torusCharacter_ne [Infinite k] {j : ℕ} {l l' : Fin j → ℤ} (h : l ≠ l') : ∃ t : Fin j → kˣ, torusCharacter t l ≠ torusCharacter t l' := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨x, hx⟩ := exists_units_zpow_ne_one (k := k) (sub_ne_zero.mpr hi)
  refine ⟨Pi.mulSingle i x, ?_⟩
  have key : ∀ m : Fin j → ℤ, torusCharacter (Pi.mulSingle i x) m = ((x ^ m i : kˣ) : k) := by
    intro m
    unfold torusCharacter
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [Pi.mulSingle_eq_of_ne hb]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  rw [key, key]
  intro he
  apply hx
  have he' : x ^ l i = x ^ l' i := Units.ext he
  rw [zpow_sub, he', mul_inv_cancel]
end
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def torusCharacterSum {j : ℕ} (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (t : Fin j → kˣ) : K := ∑ l ∈ s, torusCharacter t l • c l
theorem torusCharacterSum_one {j : ℕ} (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) : torusCharacterSum (k := k) s c 1 = ∑ l ∈ s, c l := by
  simp only [torusCharacterSum, torusCharacter_one, one_smul]
theorem mem_span_range_torusCharacterSum [Infinite k] {j : ℕ} : ∀ (n : ℕ) (s : Finset (Fin j → ℤ)), s.card = n → ∀ (c : (Fin j → ℤ) → K),
    ∀ l0 ∈ s, c l0 ∈ Submodule.span k (Set.range (torusCharacterSum (k := k) s c)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs c l0 hl0
    rw [Finset.card_eq_zero.mp hs] at hl0
    exact absurd hl0 (Finset.notMem_empty l0)
  | succ n ih =>
    intro s hs c l0 hl0
    by_cases hex : ∃ l1 ∈ s, l1 ≠ l0
    · obtain ⟨l1, hl1, hne⟩ := hex
      obtain ⟨t0, ht0⟩ := exists_torusCharacter_ne (k := k) (Ne.symm hne)
      set V := Submodule.span k (Set.range (torusCharacterSum (k := k) s c)) with hV
      set c' : (Fin j → ℤ) → K := fun l => (torusCharacter t0 l - torusCharacter t0 l1) • c l with hc'
      have key : ∀ t : Fin j → kˣ, torusCharacterSum (k := k) (s.erase l1) c' t = torusCharacterSum s c (t0 * t) - torusCharacter t0 l1 • torusCharacterSum s c t := by
        intro t
        have herase : torusCharacterSum (k := k) (s.erase l1) c' t = torusCharacterSum s c' t := by
          unfold torusCharacterSum
          apply Finset.sum_erase s
          simp [hc']
        rw [herase]
        unfold torusCharacterSum
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hc', torusCharacter_mul, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      have hsub : Submodule.span k (Set.range (torusCharacterSum (k := k) (s.erase l1) c')) ≤ V := by
        rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        rw [key]
        exact V.sub_mem (Submodule.subset_span ⟨t0 * t, rfl⟩)
          (V.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩))
      have hcard : (s.erase l1).card = n := by
        rw [Finset.card_erase_of_mem hl1, hs]
        simp
      have hmem : l0 ∈ s.erase l1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hl0⟩
      have h1 : c' l0 ∈ V := hsub (ih (s.erase l1) hcard c' l0 hmem)
      have ha : torusCharacter t0 l0 - torusCharacter t0 l1 ≠ 0 := sub_ne_zero.mpr ht0
      have h2 := V.smul_mem (torusCharacter t0 l0 - torusCharacter t0 l1)⁻¹ h1
      rw [hc'] at h2
      simp only at h2
      rwa [inv_smul_smul₀ ha] at h2
    · push Not at hex
      have hs1 : s = {l0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hl0, hex⟩
      have hF : torusCharacterSum (k := k) s c 1 = c l0 := by
        rw [torusCharacterSum_one, hs1, Finset.sum_singleton]
      rw [← hF]
      exact Submodule.subset_span ⟨1, rfl⟩
end
end Foliation.Compat.Algebra
