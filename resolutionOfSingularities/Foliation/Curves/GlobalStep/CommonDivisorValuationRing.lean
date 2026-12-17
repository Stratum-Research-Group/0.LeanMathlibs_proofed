import Foliation.Curves.GlobalStep.BlowupCentreSupport

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def IsCommonDivisorIn (O : Subalgebra k L) (S : Set K) (β : L) : Prop := ∀ y ∈ S, ∃ c ∈ O, algebraMap K L y = c * β

theorem isCommonDivisorIn_spanIn {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) {S : Set K} {β : L}
    (h : IsCommonDivisorIn O S β) : IsCommonDivisorIn O (spanIn R S) β := by
  intro y hy
  have hy' : y ∈ Submodule.span R S := hy
  refine Submodule.span_induction (p := fun y _ => ∃ c ∈ O, algebraMap K L y = c * β) (fun x hx => h x hx)
    ⟨0, O.zero_mem, by simp⟩ (fun x z _ _ hx hz => ?_) (fun b x _ hx => ?_) hy'
  · obtain ⟨c, hc, hce⟩ := hx
    obtain ⟨c', hc', hce'⟩ := hz
    exact ⟨c + c', O.add_mem hc hc', by rw [map_add, hce, hce']; ring⟩
  · obtain ⟨c, hc, hce⟩ := hx
    have hb : algebraMap K L b ∈ O := hR (mem_imageInExtension.2 ⟨b, b.2, rfl⟩)
    exact ⟨algebraMap K L b * c, O.mul_mem hb hc, by rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hce]; ring⟩

theorem isCommonDivisorIn_of_eq_mul {O : Subalgebra k L} {S : Set K} {β β' : L} (h : IsCommonDivisorIn O S β) {d : L} (hd : d ∈ O)
    (hβ : β = d * β') : IsCommonDivisorIn O S β' := by
  intro y hy
  obtain ⟨c, hc, hce⟩ := h y hy
  exact ⟨c * d, O.mul_mem hc hd, by rw [hce, hβ]; ring⟩

theorem isCommonDivisorIn_mulIdeal {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) {I J : IdealSheaf k K} {β γ : L}
    (hI : IsCommonDivisorIn O (I R) β) (hJ : IsCommonDivisorIn O (J R) γ) : IsCommonDivisorIn O (mulIdeal I J R) (β * γ) := by
  apply isCommonDivisorIn_spanIn hR
  rintro y ⟨a, ha, b, hb, rfl⟩
  obtain ⟨c, hc, hce⟩ := hI a ha
  obtain ⟨c', hc', hce'⟩ := hJ b hb
  exact ⟨c * c', O.mul_mem hc hc', by rw [map_mul, hce, hce']; ring⟩

theorem isCommonDivisorIn_addIdeal {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) {I J : IdealSheaf k K} {β : L}
    (hI : IsCommonDivisorIn O (I R) β) (hJ : IsCommonDivisorIn O (J R) β) : IsCommonDivisorIn O (addIdeal I J R) β := by
  apply isCommonDivisorIn_spanIn hR
  rintro y (hy | hy)
  · exact hI y hy
  · exact hJ y hy

theorem isCommonDivisorIn_oneIdeal {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) :
    IsCommonDivisorIn O (oneIdeal R) 1 := fun y hy => ⟨algebraMap K L y, hR (mem_imageInExtension.2 ⟨y, hy, rfl⟩), by ring⟩

theorem isCommonDivisorIn_idealProdRange {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) (I : ℕ → IdealSheaf k K)
    (β : ℕ → L) : ∀ n, (∀ j < n, IsCommonDivisorIn O (I j R) (β j)) → IsCommonDivisorIn O (idealProdRange I n R) (∏ j ∈ Finset.range n, β j)
  | 0, _ => by simp only [Finset.range_zero, Finset.prod_empty]; exact isCommonDivisorIn_oneIdeal hR
  | n + 1, h => by
    rw [Finset.prod_range_succ]
    exact isCommonDivisorIn_mulIdeal hR (isCommonDivisorIn_idealProdRange hR I β n (fun j hj => h j (Nat.lt_succ_of_lt hj)))
      (h n (Nat.lt_succ_self n))

theorem isCommonDivisorIn_idealProdRangeErase {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) (I : ℕ → IdealSheaf k K)
    (β : ℕ → L) (l : ℕ) : ∀ n, (∀ j < n, j ≠ l → IsCommonDivisorIn O (I j R) (β j)) →
      IsCommonDivisorIn O (idealProdRangeErase I l n R) (∏ j ∈ (Finset.range n).erase l, β j)
  | 0, _ => by simp only [Finset.range_zero, Finset.erase_empty, Finset.prod_empty]; exact isCommonDivisorIn_oneIdeal hR
  | n + 1, h => by
    have ih := isCommonDivisorIn_idealProdRangeErase hR I β l n (fun j hj hjl => h j (Nat.lt_succ_of_lt hj) hjl)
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
      exact isCommonDivisorIn_mulIdeal hR ih (h n (Nat.lt_succ_self n) hnl)

theorem isCommonDivisorIn_idealSumRange {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) (F : ℕ → IdealSheaf k K)
    (γ : L) : ∀ n, (∀ l ≤ n, IsCommonDivisorIn O (F l R) γ) → IsCommonDivisorIn O (idealSumRange F n R) γ
  | 0, h => h 0 le_rfl
  | n + 1, h => isCommonDivisorIn_addIdeal hR (isCommonDivisorIn_idealSumRange hR F γ n (fun l hl => h l (Nat.le_succ_of_le hl)))
      (h (n + 1) le_rfl)

theorem isCommonDivisorIn_bracketSumProdErase {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) (aK : ℕ → IdealSheaf k K) (k₀ : ℕ)
    (β : ℕ → L) (hβ : ∀ j ≤ k₀, IsCommonDivisorIn O (aK j R) (β j)) {γ : L}
    (hγ : ∀ l ≤ k₀, ∃ d ∈ O, (if l + 1 = k₀ + 1 then β k₀ else β (l + 1)) *
      ∏ j ∈ (Finset.range (k₀ + 1)).erase l, β j = d * γ) :
    IsCommonDivisorIn O (bracketSumProdErase aK k₀ R) γ := by
  apply isCommonDivisorIn_idealSumRange hR _ γ k₀
  intro l hl
  obtain ⟨d, hd, hde⟩ := hγ l hl
  refine isCommonDivisorIn_of_eq_mul (isCommonDivisorIn_mulIdeal hR (β := if l + 1 = k₀ + 1 then β k₀ else β (l + 1)) ?_
    (isCommonDivisorIn_idealProdRangeErase hR _ β l (k₀ + 1) (fun j hj hjl => ?_))) hd hde
  · unfold bracketFamilyRepeatLast
    split_ifs with h
    · exact hβ k₀ le_rfl
    · exact hβ (l + 1) (by omega)
  · unfold bracketFamilyRepeatLast; rw [if_neg (by omega)]; exact hβ j (Nat.lt_succ_iff.1 hj)

theorem isCommonDivisorIn_bracketInvariantIdeal {O : Subalgebra k L} {R : Subalgebra k K} (hR : imageInExtension R ≤ O) (aK : ℕ → IdealSheaf k K) (k₀ : ℕ)
    (β : ℕ → L) (hβ : ∀ j ≤ k₀, IsCommonDivisorIn O (aK j R) (β j)) {γ : L}
    (hγ : ∀ l ≤ k₀, ∃ d ∈ O, (if l + 1 = k₀ + 1 then β k₀ else β (l + 1)) *
      ∏ j ∈ (Finset.range (k₀ + 1)).erase l, β j = d * γ) :
    IsCommonDivisorIn O (bracketInvariantIdeal aK k₀ R) ((∏ j ∈ Finset.range (k₀ + 1), β j) * γ) :=
  isCommonDivisorIn_mulIdeal hR (isCommonDivisorIn_idealProdRange hR aK β (k₀ + 1) (fun j hj => hβ j (Nat.lt_succ_iff.1 hj)))
    (isCommonDivisorIn_bracketSumProdErase hR aK k₀ β hβ hγ)

end
end Foliation.Curves.GlobalStep
