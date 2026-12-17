import Mathlib

namespace Foliation.AllRanks.Global.InvariantIdeals

section Dual

variable {L : Type*} [Field L]

def InValuationSpan (μ : AddValuation L (WithTop ℤ)) {ρ : ℕ} (S : Set (Fin ρ → L)) (φ : Fin ρ → L) : Prop :=
  ∃ (n : ℕ) (c : Fin n → L) (g : Fin n → Fin ρ → L), (∀ l, 0 ≤ μ (c l)) ∧ (∀ l, g l ∈ S) ∧
    φ = ∑ l, c l • g l

lemma val_sum_nonneg (μ : AddValuation L (WithTop ℤ)) {ι : Type*} (s : Finset ι) (f : ι → L)
    (h : ∀ i ∈ s, 0 ≤ μ (f i)) : 0 ≤ μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))
      (AddValuation.map_add μ _ _)

lemma val_mul_nonneg (μ : AddValuation L (WithTop ℤ)) {x y : L} (hx : 0 ≤ μ x) (hy : 0 ≤ μ y) :
    0 ≤ μ (x * y) := by
  rw [AddValuation.map_mul]
  exact add_nonneg hx hy

lemma sum_fin_cons_mul {ρ : ℕ} (t : L) (a' : Fin ρ → L) (g : Fin (ρ + 1) → L) :
    ∑ i, (Fin.cons t a' : Fin (ρ + 1) → L) i * g i = t * g 0 + ∑ i, a' i * g i.succ := by
  rw [Fin.sum_univ_succ]
  simp

lemma sum_smul_apply {ρ n : ℕ} (c : Fin n → L) (g : Fin n → Fin ρ → L) (i : Fin ρ) :
    (∑ l, c l • g l) i = ∑ l, c l * g l i := by
  rw [Finset.sum_apply]
  rfl

lemma val_div_nonneg_of_min (μ : AddValuation L (WithTop ℤ)) {x w : L} (hw : w ≠ 0) (m : ℤ)
    (hm : μ w = (m : WithTop ℤ)) (hx : x ≠ 0 → ∀ n : ℤ, μ x = (n : WithTop ℤ) → m ≤ n) : 0 ≤ μ (x / w) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_div, AddValuation.map_zero]
    exact le_top
  have hne : μ x ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact hx0
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
  have hmn := hx hx0 n hn.symm
  rw [AddValuation.map_div, ← hn, hm, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  exact_mod_cast (by omega : (0 : ℤ) ≤ n - m)

theorem mem_valuationSpan_of_double_dual (μ : AddValuation L (WithTop ℤ)) (s : L) (hs : μ s = ((1 : ℤ) : WithTop ℤ)) :
    ∀ (ρ : ℕ) (S : Set (Fin ρ → L)) (N : ℤ), (∀ g ∈ S, ∀ i, ((N : ℤ) : WithTop ℤ) ≤ μ (g i)) →
    ∀ φ : Fin ρ → L, (∀ a : Fin ρ → L, (∀ g ∈ S, 0 ≤ μ (∑ i, a i * g i)) → 0 ≤ μ (∑ i, a i * φ i)) →
    InValuationSpan μ S φ := by
  classical
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hs
    exact WithTop.top_ne_coe hs
  intro ρ
  induction ρ with
  | zero =>
    intro S N _ φ _
    refine ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, ?_⟩
    funext i
    exact i.elim0
  | succ ρ ih =>
    intro S N hN φ hφ
    by_cases hA : ∀ g ∈ S, g 0 = 0
    ·
      have hφ0 : φ 0 = 0 := by
        by_contra h
        have h1 := hφ (Fin.cons ((s * φ 0)⁻¹) 0) (fun g hg => by
          rw [sum_fin_cons_mul, hA g hg]
          simp)
        rw [sum_fin_cons_mul] at h1
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
        have : (s * φ 0)⁻¹ * φ 0 = s⁻¹ := by
          field_simp
        rw [this, AddValuation.map_inv, hs, ← WithTop.LinearOrderedAddCommGroup.coe_neg] at h1
        have : (0 : ℤ) ≤ -1 := by exact_mod_cast h1
        omega
      let S' : Set (Fin ρ → L) := {g' | ∃ g ∈ S, g' = fun i => g i.succ}
      have hN' : ∀ g ∈ S', ∀ i, ((N : ℤ) : WithTop ℤ) ≤ μ (g i) := by
        rintro _ ⟨g, hg, rfl⟩ i
        exact hN g hg i.succ
      obtain ⟨n, c, g', hc, hg', hsum⟩ := ih S' N hN' (fun i => φ i.succ) (fun a' ha' => by
        have h1 := hφ (Fin.cons 0 a') (fun g hg => by
          rw [sum_fin_cons_mul, zero_mul, zero_add]
          exact ha' _ ⟨g, hg, rfl⟩)
        rwa [sum_fin_cons_mul, zero_mul, zero_add] at h1)
      choose G hG hGe using hg'
      refine ⟨n, c, G, hc, hG, ?_⟩
      funext i
      rw [sum_smul_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hφ0]
        symm
        exact Finset.sum_eq_zero (fun l _ => by rw [hA _ (hG l), mul_zero])
      · have := congrFun hsum j
        rw [sum_smul_apply] at this
        rw [this]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [hGe l]
    ·
      push_neg at hA
      obtain ⟨m, ⟨gs, hgs, hw0, hm⟩, hmin⟩ := Int.exists_least_of_bdd
        (P := fun z : ℤ => ∃ g ∈ S, g 0 ≠ 0 ∧ μ (g 0) = (z : WithTop ℤ))
        ⟨N, fun z ⟨g, hg, _, hz⟩ => by
          have := hN g hg 0
          rw [hz] at this
          exact_mod_cast this⟩
        (by
          obtain ⟨g, hg, h0⟩ := hA
          have hne : μ (g 0) ≠ ⊤ := by
            rw [Ne, AddValuation.top_iff]
            exact h0
          obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
          exact ⟨n, g, hg, h0, hn.symm⟩)
      set w := gs 0 with hwdef
      have hr : ∀ g ∈ S, 0 ≤ μ (g 0 / w) := fun g hg =>
        val_div_nonneg_of_min μ hw0 m hm (fun h0 n hn => hmin n ⟨g, hg, h0, hn⟩)
      let S' : Set (Fin ρ → L) := {g' | ∃ g ∈ S, g' = fun i => g i.succ - g 0 / w * gs i.succ}
      have hN' : ∀ g ∈ S', ∀ i, ((N : ℤ) : WithTop ℤ) ≤ μ (g i) := by
        rintro _ ⟨g, hg, rfl⟩ i
        refine le_trans (le_min (hN g hg i.succ) ?_) (AddValuation.map_sub μ _ _)
        rw [AddValuation.map_mul]
        have := add_le_add (hr g hg) (hN gs hgs i.succ)
        rwa [zero_add] at this
      have key : ∀ (a' : Fin ρ → L) (g : Fin (ρ + 1) → L),
          ∑ i, (Fin.cons (-((∑ i, a' i * gs i.succ) / w)) a' : Fin (ρ + 1) → L) i * g i =
            ∑ i, a' i * (g i.succ - g 0 / w * gs i.succ) := by
        intro a' g
        rw [sum_fin_cons_mul]
        have : ∑ i, a' i * (g i.succ - g 0 / w * gs i.succ) =
            ∑ i, a' i * g i.succ - g 0 / w * ∑ i, a' i * gs i.succ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        rw [this]
        field_simp
        ring
      obtain ⟨n, c, g', hc, hg', hsum⟩ := ih S' N hN' (fun i => φ i.succ - φ 0 / w * gs i.succ)
        (fun a' ha' => by
          have h1 := hφ _ (fun g hg => by
            rw [key]
            exact ha' _ ⟨g, hg, rfl⟩)
          rwa [key] at h1)
      choose G hG hGe using hg'
      have hφw : 0 ≤ μ (φ 0 / w) := by
        have h1 := hφ (Fin.cons w⁻¹ 0) (fun g hg => by
          rw [sum_fin_cons_mul]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          rw [inv_mul_eq_div]
          exact hr g hg)
        rw [sum_fin_cons_mul] at h1
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
        rwa [inv_mul_eq_div] at h1
      refine ⟨n + 1, Fin.cons (φ 0 / w - ∑ l, c l * (G l 0 / w)) c, Fin.cons gs G, ?_, ?_, ?_⟩
      · intro l
        refine Fin.cases ?_ (fun l => ?_) l
        · simp only [Fin.cons_zero]
          refine le_trans (le_min hφw ?_) (AddValuation.map_sub μ _ _)
          exact val_sum_nonneg μ _ _ (fun l _ => val_mul_nonneg μ (hc l) (hr _ (hG l)))
        · simp only [Fin.cons_succ]
          exact hc l
      · intro l
        refine Fin.cases ?_ (fun l => ?_) l
        · simpa using hgs
        · simpa using hG l
      · funext i
        rw [sum_smul_apply, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        refine Fin.cases ?_ (fun j => ?_) i
        · have : (∑ l, c l * (G l 0 / w)) * w = ∑ l, c l * G l 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [mul_assoc, div_mul_cancel₀ _ hw0]
          rw [← hwdef, sub_mul, this, div_mul_cancel₀ _ hw0]
          ring
        · have h1 := congrFun hsum j
          rw [sum_smul_apply] at h1
          have h2 : ∑ l, c l * g' l j = ∑ l, c l * G l j.succ - (∑ l, c l * (G l 0 / w)) * gs j.succ := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [hGe l]
            ring
          rw [h2] at h1
          linear_combination h1

end Dual

end Foliation.AllRanks.Global.InvariantIdeals
