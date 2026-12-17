import Foliation.Compat.Resolution.PerfectBaseField
import Foliation.Compat.Algebra.LogChartLocalStructure
import Foliation.Compat.Algebra.TorusCharacters
open scoped BigOperators
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u

section

section
variable {k : Type u} [Field k]

private theorem torusCharacter_at_one {j : ℕ} (l : Fin j → ℤ) : torusCharacter (1 : Fin j → kˣ) l = 1 := by
  simp [torusCharacter]

private theorem torusCharacter_at_mul {j : ℕ} (t u : Fin j → kˣ) (l : Fin j → ℤ) :
    torusCharacter (t * u) l = torusCharacter t l * torusCharacter u l := by
  simp only [torusCharacter, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]

private theorem exists_units_zpow_ne_one_of_infinite [Infinite k] {d : ℤ} (hd : d ≠ 0) : ∃ x : kˣ, x ^ d ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hn : 0 < d.natAbs * d.natAbs := Nat.mul_pos (Int.natAbs_pos.mpr hd) (Int.natAbs_pos.mpr hd)
  have hpow : ∀ x : kˣ, x ^ (d.natAbs * d.natAbs) = 1 := by
    intro x
    have h1 : x ^ (d * d) = 1 := by rw [zpow_mul, h x, one_zpow]
    rw [← Int.natAbs_mul_self, zpow_natCast] at h1
    exact h1
  have hfin : {x : k | x ≠ 0}.Finite := by
    refine (Polynomial.nthRoots (d.natAbs * d.natAbs) (1 : k)).toFinset.finite_toSet.subset ?_
    intro x hx
    simp only [Multiset.mem_toFinset, Finset.mem_coe]
    rw [Polynomial.mem_nthRoots hn]
    have h2 := congrArg Units.val (hpow (Units.mk0 x hx))
    simpa using h2
  apply Set.infinite_univ (α := k)
  refine (hfin.insert 0).subset fun x _ => ?_
  by_cases hx : x = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hx)
  · exact Set.mem_insert_iff.mpr (Or.inr hx)

private theorem exists_torusCharacter_ne_of_infinite [Infinite k] {j : ℕ} {l l' : Fin j → ℤ} (h : l ≠ l') :
    ∃ t : Fin j → kˣ, torusCharacter t l ≠ torusCharacter t l' := by
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ l' i := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  obtain ⟨x, hx⟩ := exists_units_zpow_ne_one_of_infinite (k := k) (sub_ne_zero.mpr hi)
  refine ⟨Pi.mulSingle i x, fun heq => hx ?_⟩
  have key : ∀ m : Fin j → ℤ, (∏ i', (Pi.mulSingle i x : Fin j → kˣ) i' ^ m i') = x ^ m i := by
    intro m
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [Pi.mulSingle_eq_of_ne hb]
    · simp
  have heq' : (x ^ l i : kˣ) = x ^ l' i := by
    apply Units.ext
    have h3 := heq
    simp only [torusCharacter, key] at h3
    exact h3
  rw [zpow_sub, heq', mul_inv_cancel]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem mem_span_range_torusCharacterSum_of_infinite [Infinite k] {j : ℕ} : ∀ (n : ℕ) (s : Finset (Fin j → ℤ)), s.card = n →
    ∀ (c : (Fin j → ℤ) → K), ∀ l0 ∈ s, c l0 ∈ Submodule.span k (Set.range (torusCharacterSum (k := k) s c)) := by
  intro n
  induction n with
  | zero =>
    intro s hs c l0 hl0
    simp [Finset.card_eq_zero.mp hs] at hl0
  | succ n ih =>
    intro s hs c l0 hl0
    by_cases hsing : ∀ l1 ∈ s, l1 = l0
    · have hs1 : s = {l0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hl0, hsing⟩
      subst hs1
      apply Submodule.subset_span
      refine ⟨1, ?_⟩
      simp [torusCharacterSum, torusCharacter_at_one]
    · push Not at hsing
      obtain ⟨l1, hl1, hne⟩ := hsing
      obtain ⟨t, ht⟩ := exists_torusCharacter_ne_of_infinite (k := k) (Ne.symm hne)
      let c' : (Fin j → ℤ) → K := fun l => (torusCharacter t l - torusCharacter t l1) • c l
      have hF' : ∀ u, torusCharacterSum (k := k) (s.erase l1) c' u ∈ Submodule.span k (Set.range (torusCharacterSum (k := k) s c)) := by
        intro u
        have e1 : torusCharacterSum (k := k) (s.erase l1) c' u = torusCharacterSum (k := k) s c' u := by
          unfold torusCharacterSum
          rw [← Finset.sum_erase_add _ _ hl1]
          simp [c']
        have e2 : torusCharacterSum (k := k) s c' u = torusCharacterSum (k := k) s c (t * u) - torusCharacter t l1 • torusCharacterSum (k := k) s c u := by
          unfold torusCharacterSum
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [c']
          rw [smul_smul, torusCharacter_at_mul, smul_smul, ← sub_smul]
          congr 1
          ring
        rw [e1, e2]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      have hcard : (s.erase l1).card = n := by
        rw [Finset.card_erase_of_mem hl1, hs]
        rfl
      have h0 : c' l0 ∈ Submodule.span k (Set.range (torusCharacterSum (k := k) s c)) := by
        have h4 := ih (s.erase l1) hcard c' l0 (Finset.mem_erase.mpr ⟨Ne.symm hne, hl0⟩)
        refine (Submodule.span_le.mpr ?_) h4
        rintro _ ⟨u, rfl⟩
        exact hF' u
      have hne0 : torusCharacter t l0 - torusCharacter t l1 ≠ 0 := sub_ne_zero.mpr ht
      have h5 : c l0 = (torusCharacter t l0 - torusCharacter t l1)⁻¹ • c' l0 := by
        simp only [c', smul_smul, inv_mul_cancel₀ hne0, one_smul]
      rw [h5]
      exact Submodule.smul_mem _ _ h0

end

end

open Algebra in
theorem invariantIdealHomogeneous (k : Type u) [Field k] [Desingularization.PerfectBaseField k] [Infinite k] (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hT : LogCharts.TorusActsByAutomorphisms k) :
    InvariantIdealIsHomogeneous k := by
  intro K _ _ j G A I _ hGA hIA hspan hσ
  have hspan' : ((Submodule.span (↥A) I : Submodule (↥A) K) : Set K) = I := hspan
  let P : Submodule k K := (Submodule.span (↥A) I).restrictScalars k
  have hP : ∀ y, y ∈ P ↔ y ∈ I := by
    intro y
    rw [Submodule.restrictScalars_mem, ← SetLike.mem_coe, hspan']
  have key : ∀ x ∈ I, ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K),
      (∀ l, c l ∈ G.pc l) ∧ (∀ l ∈ s, c l ∈ I) ∧ x = ∑ l ∈ s, c l := by
    intro x hx
    obtain ⟨s, c, hc, hxs⟩ := hG.decomp hGA (hIA hx)
    refine ⟨s, c, fun l => (hc l).1, ?_, hxs⟩
    have hFI : ∀ t : Fin j → kˣ, torusCharacterSum (k := k) s c t ∈ P := by
      intro t
      obtain ⟨σ, hσt⟩ := hT K j G t
      have hmem : σ x ∈ I := hσ σ (fun l f hf => ⟨_, hσt l f hf⟩) x hx
      have hσx : σ x = torusCharacterSum (k := k) s c t := by
        rw [hxs, map_sum]
        unfold torusCharacterSum
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hσt l (c l) (hc l).1, Algebra.smul_def]
        rfl
      rw [hP, ← hσx]
      exact hmem
    intro l hl
    have h6 := mem_span_range_torusCharacterSum_of_infinite (k := k) s.card s rfl c l hl
    rw [← hP]
    refine (Submodule.span_le.mpr ?_) h6
    rintro _ ⟨t, rfl⟩
    exact hFI t
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s, c, hc, hcI, rfl⟩ := key x hx
    show _ ∈ ((Submodule.span (↥A) {f | f ∈ I ∧ IsHomogeneous G f} : Submodule (↥A) K) : Set K)
    exact Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨hcI l hl, l, hc l⟩
  · intro x hx
    have hx' : x ∈ ((Submodule.span (↥A) {f | f ∈ I ∧ IsHomogeneous G f} : Submodule (↥A) K) : Set K) := hx
    rw [← hspan']
    exact Submodule.span_mono (by intro y hy; exact hy.1) hx'

end Foliation.Compat.Algebra
