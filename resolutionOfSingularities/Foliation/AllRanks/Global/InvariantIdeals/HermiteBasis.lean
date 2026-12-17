import Foliation.AllRanks.Global.InvariantIdeals.DoubleDualityOfLattices

namespace Foliation.AllRanks.Global.InvariantIdeals

section Herm

variable {L : Type*} [Field L]

lemma val_sum_ge (μ : AddValuation L (WithTop ℤ)) {ι : Type*} (s : Finset ι) (f : ι → L) (M : WithTop ℤ)
    (h : ∀ i ∈ s, M ≤ μ (f i)) : M ≤ μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))
      (AddValuation.map_add μ _ _)

theorem triangular_solution_eq_zero {R : Type*} [Field R] {N : ℕ} (b : Fin N → Fin N → R) (htri : ∀ i j, j < i → b i j = 0)
    (hdiag : ∀ i, b i i ≠ 0) (y : Fin N → R) (m : ℕ) (h : ∀ j : Fin N, (j : ℕ) < m → ∑ i, y i * b i j = 0) :
    ∀ i : Fin N, (i : ℕ) < m → y i = 0 := by
  classical
  have key : ∀ n : ℕ, ∀ i : Fin N, (i : ℕ) = n → n < m → y i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hnm
      have h1 := h i (by rw [hi]; exact hnm)
      rw [Finset.sum_eq_single i] at h1
      · exact (mul_eq_zero.1 h1).resolve_right (hdiag i)
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hjn : (j : ℕ) < n := by rw [← hi]; exact hlt
          rw [ih j hjn j rfl (lt_trans hjn hnm), zero_mul]
        · rw [htri j i hgt, mul_zero]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
  exact fun i hi => key i i rfl hi

theorem exists_hermite_basis (μ : AddValuation L (WithTop ℤ)) :
    ∀ (N : ℕ) (Λ : Set (Fin N → L)),
    (∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ) → (∀ c : L, 0 ≤ μ c → ∀ x ∈ Λ, c • x ∈ Λ) →
    (∃ M : ℤ, ∀ x ∈ Λ, ∀ i, (M : WithTop ℤ) ≤ μ (x i)) →
    (∀ i, ∃ c : L, c ≠ 0 ∧ (Pi.single i c : Fin N → L) ∈ Λ) →
    ∃ b : Fin N → Fin N → L, (∀ i, b i ∈ Λ) ∧ (∀ i j, j < i → b i j = 0) ∧ (∀ i, b i i ≠ 0) ∧
      ∀ x ∈ Λ, ∃ c : Fin N → L, (∀ i, 0 ≤ μ (c i)) ∧ x = ∑ i, c i • b i := by
  classical
  intro N
  induction N with
  | zero =>
    intro Λ _ _ _ _
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x _ => ?_⟩
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    funext i
    exact i.elim0
  | succ N ih =>
    intro Λ hadd hsmul hbd hfull
    obtain ⟨M, hM⟩ := hbd
    obtain ⟨c0, hc0, hc0Λ⟩ := hfull 0
    obtain ⟨m, ⟨gs, hgs, hw0, hm⟩, hmin⟩ := Int.exists_least_of_bdd
      (P := fun z : ℤ => ∃ g ∈ Λ, g 0 ≠ 0 ∧ μ (g 0) = (z : WithTop ℤ))
      ⟨M, fun z ⟨g, hg, _, hz⟩ => by
        have := hM g hg 0
        rw [hz] at this
        exact_mod_cast this⟩
      (by
        have h0 : (Pi.single 0 c0 : Fin (N + 1) → L) 0 ≠ 0 := by simpa using hc0
        have hne : μ ((Pi.single 0 c0 : Fin (N + 1) → L) 0) ≠ ⊤ := by
          rw [Ne, AddValuation.top_iff]
          exact h0
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
        exact ⟨n, _, hc0Λ, h0, hn.symm⟩)
    have hr : ∀ g ∈ Λ, 0 ≤ μ (g 0 / gs 0) := fun g hg =>
      val_div_nonneg_of_min μ hw0 m hm (fun h0 n hn => hmin n ⟨g, hg, h0, hn⟩)
    have hsub : ∀ x ∈ Λ, x - (x 0 / gs 0) • gs ∈ Λ := by
      intro x hx
      have := hadd x hx _ (hsmul (-(x 0 / gs 0)) (by rw [AddValuation.map_neg]; exact hr x hx) gs hgs)
      rwa [neg_smul, ← sub_eq_add_neg] at this
    let Λ' : Set (Fin N → L) := {y | ∃ x ∈ Λ, x 0 = 0 ∧ y = fun i => x i.succ}
    have hadd' : ∀ x ∈ Λ', ∀ y ∈ Λ', x + y ∈ Λ' := by
      rintro _ ⟨x, hx, hx0, rfl⟩ _ ⟨y, hy, hy0, rfl⟩
      exact ⟨x + y, hadd x hx y hy, by simp [hx0, hy0], rfl⟩
    have hsmul' : ∀ c : L, 0 ≤ μ c → ∀ x ∈ Λ', c • x ∈ Λ' := by
      rintro c hc _ ⟨x, hx, hx0, rfl⟩
      exact ⟨c • x, hsmul c hc x hx, by simp [hx0], rfl⟩
    have hbd' : ∃ M : ℤ, ∀ x ∈ Λ', ∀ i, (M : WithTop ℤ) ≤ μ (x i) := ⟨M, by
      rintro _ ⟨x, hx, _, rfl⟩ i
      exact hM x hx i.succ⟩
    have hfull' : ∀ i, ∃ c : L, c ≠ 0 ∧ (Pi.single i c : Fin N → L) ∈ Λ' := by
      intro i
      obtain ⟨c, hc, hcΛ⟩ := hfull i.succ
      refine ⟨c, hc, Pi.single i.succ c, hcΛ, ?_, ?_⟩
      · simp [Pi.single_apply, Fin.succ_ne_zero]
      · funext j
        simp [Pi.single_apply]
    obtain ⟨b', hb'Λ, hb'tri, hb'diag, hb'span⟩ := ih Λ' hadd' hsmul' hbd' hfull'
    choose X hX hX0 hXe using hb'Λ
    refine ⟨Fin.cons gs X, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hgs
      · simpa using hX i
    · intro i j hji
      revert hji
      refine Fin.cases ?_ (fun i => ?_) i
      · intro hji
        exact absurd hji (Fin.not_lt_zero j)
      · intro hji
        simp only [Fin.cons_succ]
        revert hji
        refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          exact hX0 i
        · intro hji
          have hlt : j < i := Fin.succ_lt_succ_iff.1 hji
          have h := hb'tri i j hlt
          rw [hXe i] at h
          exact h
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hw0
      · simp only [Fin.cons_succ]
        have h := hb'diag i
        rw [hXe i] at h
        exact h
    · intro x hx
      have hmem : (fun i => (x - (x 0 / gs 0) • gs) i.succ) ∈ Λ' := by
        refine ⟨_, hsub x hx, ?_, rfl⟩
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hw0, sub_self]
      obtain ⟨c', hc', hxe⟩ := hb'span _ hmem
      refine ⟨Fin.cons (x 0 / gs 0) c', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hr x hx
        · simpa using hc' i
      · funext j
        rw [sum_smul_apply, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Finset.sum_eq_zero (fun i _ => by rw [hX0 i, mul_zero]), add_zero, div_mul_cancel₀ _ hw0]
        · have h := congrFun hxe j
          rw [sum_smul_apply] at h
          simp only [hXe, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
          linear_combination h

end Herm

end Foliation.AllRanks.Global.InvariantIdeals
