import Foliation.Curves.GlobalStep.DerivPowerGluing

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_mulIdeal {I J : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ I R) (hb : b ∈ J R) :
    a * b ∈ mulIdeal I J R := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem mem_addIdeal_left {I J : IdealSheaf k K} {R : Subalgebra k K} {a : K} (ha : a ∈ I R) : a ∈ addIdeal I J R :=
  Submodule.subset_span (Or.inl ha)

theorem mem_addIdeal_right {I J : IdealSheaf k K} {R : Subalgebra k K} {a : K} (ha : a ∈ J R) : a ∈ addIdeal I J R :=
  Submodule.subset_span (Or.inr ha)

theorem prod_mem_idealProdRange (I : ℕ → IdealSheaf k K) {R : Subalgebra k K} (y : ℕ → K) :
    ∀ n, (∀ j < n, y j ∈ I j R) → (∏ j ∈ Finset.range n, y j) ∈ idealProdRange I n R
  | 0, _ => by simp only [Finset.range_zero, Finset.prod_empty]; exact R.one_mem
  | n + 1, h => by
    rw [Finset.prod_range_succ]
    exact mul_mem_mulIdeal (prod_mem_idealProdRange I y n (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self n))

theorem prod_erase_mem_idealProdRangeErase (I : ℕ → IdealSheaf k K) {R : Subalgebra k K} (y : ℕ → K) (l : ℕ) :
    ∀ n, (∀ j < n, j ≠ l → y j ∈ I j R) → (∏ j ∈ (Finset.range n).erase l, y j) ∈ idealProdRangeErase I l n R
  | 0, _ => by simp only [Finset.range_zero, Finset.erase_empty, Finset.prod_empty]; exact R.one_mem
  | n + 1, h => by
    have ih := prod_erase_mem_idealProdRangeErase I y l n (fun j hj hjl => h j (Nat.lt_succ_of_lt hj) hjl)
    by_cases hnl : n = l
    · subst hnl
      have : (Finset.range (n + 1)).erase n = Finset.range n := by
        rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
      simp only [idealProdRangeErase, this]
      rwa [Finset.erase_eq_of_notMem Finset.notMem_range_self] at ih
    · have : (Finset.range (n + 1)).erase l = insert n ((Finset.range n).erase l) := by
        rw [Finset.range_add_one, Finset.erase_insert_of_ne hnl]
      simp only [idealProdRangeErase, if_neg hnl, this]
      rw [Finset.prod_insert (fun h' => Finset.notMem_range_self (Finset.mem_of_mem_erase h')), mul_comm]
      exact mul_mem_mulIdeal ih (h n (Nat.lt_succ_self n) hnl)

theorem mem_idealSumRange_of_le (F : ℕ → IdealSheaf k K) {R : Subalgebra k K} {x : K} {l : ℕ} (hx : x ∈ F l R) :
    ∀ n, l ≤ n → x ∈ idealSumRange F n R
  | 0, h => by rw [Nat.le_zero.1 h] at hx; exact hx
  | n + 1, h => by
    rcases Nat.lt_or_ge l (n + 1) with h' | h'
    · exact mem_addIdeal_left (mem_idealSumRange_of_le F hx n (Nat.lt_succ_iff.1 h'))
    · rw [le_antisymm h h'] at hx; exact mem_addIdeal_right hx

theorem mem_bracketSumProdErase (aK : ℕ → IdealSheaf k K) (k₀ : ℕ) {R : Subalgebra k K} (y : ℕ → K)
    (hy : ∀ j ≤ k₀, y j ∈ aK j R) {l : ℕ} (hl : l ≤ k₀) :
    (if l + 1 = k₀ + 1 then y k₀ else y (l + 1)) * ∏ j ∈ (Finset.range (k₀ + 1)).erase l, y j ∈ bracketSumProdErase aK k₀ R := by
  apply mem_idealSumRange_of_le _ _ k₀ hl
  apply mul_mem_mulIdeal
  · unfold bracketFamilyRepeatLast
    split_ifs with h
    · exact hy k₀ le_rfl
    · exact hy (l + 1) (by omega)
  · refine prod_erase_mem_idealProdRangeErase _ y l (k₀ + 1) (fun j hj _ => ?_)
    unfold bracketFamilyRepeatLast
    rw [if_neg (by omega)]
    exact hy j (Nat.lt_succ_iff.1 hj)

theorem mem_bracketInvariantIdeal (aK : ℕ → IdealSheaf k K) (k₀ : ℕ) {R : Subalgebra k K} (y : ℕ → K)
    (hy : ∀ j ≤ k₀, y j ∈ aK j R) {l : ℕ} (hl : l ≤ k₀) :
    (∏ j ∈ Finset.range (k₀ + 1), y j) *
      ((if l + 1 = k₀ + 1 then y k₀ else y (l + 1)) * ∏ j ∈ (Finset.range (k₀ + 1)).erase l, y j) ∈ bracketInvariantIdeal aK k₀ R :=
  mul_mem_mulIdeal (prod_mem_idealProdRange aK y (k₀ + 1) (fun j hj => hy j (Nat.lt_succ_iff.1 hj)))
    (mem_bracketSumProdErase aK k₀ y hy hl)

variable [Desingularization.PerfectBaseField k]

theorem isCoherentIdeal_idealProdRange {V : Model k K} (I : ℕ → IdealSheaf k K) (hI : ∀ j, IsCoherentIdeal V (I j)) :
    ∀ n, IsCoherentIdeal V (idealProdRange I n)
  | 0 => ((ChartProperties.idealSheafAxioms k).ops (hI 0) (hI 0)).2.2.2.2
  | n + 1 => ((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_idealProdRange I hI n) (hI n)).1

theorem isCoherentIdeal_idealProdRangeErase {V : Model k K} (I : ℕ → IdealSheaf k K) (hI : ∀ j, IsCoherentIdeal V (I j)) (l : ℕ) :
    ∀ n, IsCoherentIdeal V (idealProdRangeErase I l n)
  | 0 => ((ChartProperties.idealSheafAxioms k).ops (hI 0) (hI 0)).2.2.2.2
  | n + 1 => by
    unfold idealProdRangeErase
    split_ifs
    · exact isCoherentIdeal_idealProdRangeErase I hI l n
    · exact ((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_idealProdRangeErase I hI l n) (hI n)).1

theorem isCoherentIdeal_idealSumRange {V : Model k K} (F : ℕ → IdealSheaf k K) (hF : ∀ j, IsCoherentIdeal V (F j)) :
    ∀ n, IsCoherentIdeal V (idealSumRange F n)
  | 0 => hF 0
  | n + 1 => ((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_idealSumRange F hF n) (hF (n + 1))).2.1

theorem isCoherentIdeal_bracketSumProdErase_and_bracketInvariantIdeal {V : Model k K} (aK : ℕ → IdealSheaf k K) (hI : ∀ j, IsCoherentIdeal V (aK j)) (k₀ : ℕ) :
    IsCoherentIdeal V (bracketSumProdErase aK k₀) ∧ IsCoherentIdeal V (bracketInvariantIdeal aK k₀) := by
  have hB : ∀ j, IsCoherentIdeal V (bracketFamilyRepeatLast aK k₀ j) := fun j => by unfold bracketFamilyRepeatLast; split_ifs <;> exact hI _
  have hnn : IsCoherentIdeal V (bracketSumProdErase aK k₀) := isCoherentIdeal_idealSumRange _ (fun l =>
    ((ChartProperties.idealSheafAxioms k).ops (hB (l + 1)) (isCoherentIdeal_idealProdRangeErase _ hB l (k₀ + 1))).1) k₀
  exact ⟨hnn, ((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_idealProdRange aK hI (k₀ + 1)) hnn).1⟩

theorem isCosupportedIn_idealProdRange {V : Model k K} (hVV : IsOpenSubspace V V) {π : IdealSheaf k K} (I : ℕ → IdealSheaf k K)
    (hI : ∀ j, IsCoherentIdeal V (I j)) (hc : ∀ j, IsCosupportedIn V (I j) π) (h1 : IsCosupportedIn V oneIdeal π) :
    ∀ n, IsCosupportedIn V (idealProdRange I n) π
  | 0 => h1
  | n + 1 => ((ChartProperties.idealSheafAxioms k).ops_cos hVV (isCoherentIdeal_idealProdRange I hI n) (hI n)
      (isCosupportedIn_idealProdRange hVV I hI hc h1 n)).1 (hc n)

theorem isCosupportedIn_idealProdRangeErase {V : Model k K} (hVV : IsOpenSubspace V V) {π : IdealSheaf k K} (I : ℕ → IdealSheaf k K)
    (hI : ∀ j, IsCoherentIdeal V (I j)) (hc : ∀ j, IsCosupportedIn V (I j) π) (h1 : IsCosupportedIn V oneIdeal π) (l : ℕ) :
    ∀ n, IsCosupportedIn V (idealProdRangeErase I l n) π
  | 0 => h1
  | n + 1 => by
    unfold idealProdRangeErase
    split_ifs
    · exact isCosupportedIn_idealProdRangeErase hVV I hI hc h1 l n
    · exact ((ChartProperties.idealSheafAxioms k).ops_cos hVV (isCoherentIdeal_idealProdRangeErase I hI l n) (hI n)
        (isCosupportedIn_idealProdRangeErase hVV I hI hc h1 l n)).1 (hc n)

theorem isCosupportedIn_idealSumRange {V : Model k K} (hVV : IsOpenSubspace V V) {π : IdealSheaf k K} (F : ℕ → IdealSheaf k K)
    (hF : ∀ j, IsCoherentIdeal V (F j)) (h0 : IsCosupportedIn V (F 0) π) : ∀ n, IsCosupportedIn V (idealSumRange F n) π
  | 0 => h0
  | n + 1 => ((ChartProperties.idealSheafAxioms k).ops_cos hVV (isCoherentIdeal_idealSumRange F hF n) (hF (n + 1))
      (isCosupportedIn_idealSumRange hVV F hF h0 n)).2.1

theorem isCosupportedIn_bracketInvariantIdeal {V : Model k K} (hVV : IsOpenSubspace V V) {π : IdealSheaf k K} (aK : ℕ → IdealSheaf k K)
    (hI : ∀ j, IsCoherentIdeal V (aK j)) (hc : ∀ j, IsCosupportedIn V (aK j) π) (h1 : IsCosupportedIn V oneIdeal π) (k₀ : ℕ) :
    IsCosupportedIn V (bracketInvariantIdeal aK k₀) π := by
  have hB : ∀ j, IsCoherentIdeal V (bracketFamilyRepeatLast aK k₀ j) := fun j => by unfold bracketFamilyRepeatLast; split_ifs <;> exact hI _
  have hBc : ∀ j, IsCosupportedIn V (bracketFamilyRepeatLast aK k₀ j) π := fun j => by unfold bracketFamilyRepeatLast; split_ifs <;> exact hc _
  have hterm : ∀ l, IsCoherentIdeal V (mulIdeal (bracketFamilyRepeatLast aK k₀ (l + 1)) (idealProdRangeErase (bracketFamilyRepeatLast aK k₀) l (k₀ + 1))) :=
    fun l => ((ChartProperties.idealSheafAxioms k).ops (hB (l + 1)) (isCoherentIdeal_idealProdRangeErase _ hB l (k₀ + 1))).1
  have hnn : IsCosupportedIn V (bracketSumProdErase aK k₀) π := isCosupportedIn_idealSumRange hVV _ hterm
    (((ChartProperties.idealSheafAxioms k).ops_cos hVV (hB 1) (isCoherentIdeal_idealProdRangeErase _ hB 0 (k₀ + 1)) (hBc 1)).1
      (isCosupportedIn_idealProdRangeErase hVV _ hB hBc h1 0 (k₀ + 1))) k₀
  exact ((ChartProperties.idealSheafAxioms k).ops_cos hVV (isCoherentIdeal_idealProdRange aK hI (k₀ + 1)) (isCoherentIdeal_bracketSumProdErase_and_bracketInvariantIdeal aK hI k₀).1
    (isCosupportedIn_idealProdRange hVV aK hI hc h1 (k₀ + 1))).1 hnn

end
end Foliation.Curves.GlobalStep
