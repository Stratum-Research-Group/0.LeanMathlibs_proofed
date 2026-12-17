import Mathlib
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable {E : Type*} [Field E] (w : Valuation E ℝ≥0)

theorem valuation_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → E) (B : ι → ℝ≥0) (d : ℝ≥0)
    (ha : ∀ i ∈ s, w (a i) ≤ B i) (hb : ∀ i ∈ s, w (b i) ≤ B i) (hd : ∀ i ∈ s, w (a i - b i) ≤ B i * d) :
    w (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ (∏ i ∈ s, B i) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i
        = (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_prod]
      calc w (a j - b j) * ∏ i ∈ s, w (a i) ≤ (B j * d) * ∏ i ∈ s, B i :=
            mul_le_mul' (hd j (by simp)) (Finset.prod_le_prod' fun i hi => ha i (by simp [hi]))
        _ = B j * (∏ i ∈ s, B i) * d := by ring
    · rw [map_mul]
      calc w (b j) * w (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ B j * ((∏ i ∈ s, B i) * d) :=
            mul_le_mul' (hb j (by simp)) (ih (fun i hi => ha i (by simp [hi])) (fun i hi => hb i (by simp [hi]))
              (fun i hi => hd i (by simp [hi])))
        _ = B j * (∏ i ∈ s, B i) * d := by ring

theorem valuation_pow_sub_pow_le (a b : E) (B d : ℝ≥0) (ha : w a ≤ B) (hb : w b ≤ B) (hd : w (a - b) ≤ B * d) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ B ^ k * d := by
  have := valuation_prod_sub_prod_le w (Finset.range k) (fun _ => a) (fun _ => b) (fun _ => B) d (fun _ _ => ha) (fun _ _ => hb)
    (fun _ _ => hd)
  simpa [Finset.prod_const, Finset.card_range] using this

theorem valuation_prod_le {ι : Type*} (s : Finset ι) (a : ι → E) (B : ι → ℝ≥0) (ha : ∀ i ∈ s, w (a i) ≤ B i) :
    w (∏ i ∈ s, a i) ≤ ∏ i ∈ s, B i := by
  rw [map_prod]; exact Finset.prod_le_prod' ha

noncomputable def supValuation {σ : Type*} [Fintype σ] (V : σ → E) : ℝ≥0 := Finset.univ.sup fun i => w (V i)

theorem le_supValuation {σ : Type*} [Fintype σ] (V : σ → E) (i : σ) : w (V i) ≤ supValuation w V :=
  Finset.le_sup (f := fun i => w (V i)) (Finset.mem_univ i)

theorem supValuation_le {σ : Type*} [Fintype σ] {V : σ → E} {c : ℝ≥0} (h : ∀ i, w (V i) ≤ c) : supValuation w V ≤ c :=
  Finset.sup_le fun i _ => h i

theorem supValuation_sub_le_max {σ : Type*} [Fintype σ] (U V W : σ → E) : supValuation w (U - W) ≤ max (supValuation w (U - V)) (supValuation w (V - W)) :=
  supValuation_le w fun i => by
    have : U i - W i = (U i - V i) + (V i - W i) := by ring
    simp only [Pi.sub_apply, this]
    exact (Valuation.map_add _ _ _).trans (max_le_max (le_supValuation w (U - V) i) (le_supValuation w (V - W) i))

theorem supValuation_sub_comm {σ : Type*} [Fintype σ] (U V : σ → E) : supValuation w (U - V) = supValuation w (V - U) := by
  unfold supValuation; congr 1; funext i; simp [Valuation.map_sub_swap]

def closure (S : Set E) : Set E := {a | InValuationClosure w {a} S}

theorem mem_closure_iff {S : Set E} {a : E} : a ∈ closure w S ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ S, w (a - b) < ε := by
  simp [closure, InValuationClosure]

theorem subset_closure (S : Set E) : S ⊆ closure w S := fun a ha => (mem_closure_iff w).2 fun ε hε => ⟨a, ha, by simpa using hε⟩

theorem mem_closure_of_mem_closure_closure {S : Set E} {a : E} (h : a ∈ closure w (closure w S)) : a ∈ closure w S := by
  rw [mem_closure_iff] at h ⊢
  intro ε hε
  obtain ⟨b, hb, hab⟩ := h ε hε
  obtain ⟨c, hc, hbc⟩ := (mem_closure_iff w).1 hb ε hε
  refine ⟨c, hc, ?_⟩
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact (Valuation.map_add _ _ _).trans_lt (max_lt hab hbc)

theorem closure_mono {S T : Set E} (h : S ⊆ T) : closure w S ⊆ closure w T := fun a ha => (mem_closure_iff w).2 fun ε hε => by
  obtain ⟨b, hb, h'⟩ := (mem_closure_iff w).1 ha ε hε; exact ⟨b, h hb, h'⟩

theorem add_mem_closure (R : Subring E) {a a' : E} (ha : a ∈ closure w R) (ha' : a' ∈ closure w R) : a + a' ∈ closure w R := by
  rw [mem_closure_iff] at *
  intro ε hε
  obtain ⟨b, hb, h1⟩ := ha ε hε
  obtain ⟨b', hb', h2⟩ := ha' ε hε
  refine ⟨b + b', R.add_mem hb hb', ?_⟩
  have : a + a' - (b + b') = (a - b) + (a' - b') := by ring
  rw [this]; exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)

theorem neg_mem_closure (R : Subring E) {a : E} (ha : a ∈ closure w R) : -a ∈ closure w R := by
  rw [mem_closure_iff] at *
  intro ε hε
  obtain ⟨b, hb, h1⟩ := ha ε hε
  refine ⟨-b, R.neg_mem hb, ?_⟩
  have : -a - -b = -(a - b) := by ring
  rw [this, Valuation.map_neg]; exact h1

theorem mul_mem_closure (R : Subring E) {a a' : E} (ha : a ∈ closure w R) (ha' : a' ∈ closure w R) : a * a' ∈ closure w R := by
  rw [mem_closure_iff] at *
  intro ε hε
  set M : ℝ≥0 := max (max (w a) (w a')) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  set η : ℝ≥0 := min ε 1 / M with hη
  have hη0 : 0 < η := div_pos (lt_min hε one_pos) hM0
  have hηM : η * M = min ε 1 := by rw [hη, div_mul_cancel₀ _ hM0.ne']
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hM0]; exact (min_le_right _ _).trans hM1
  obtain ⟨b, hb, h1⟩ := ha η hη0
  obtain ⟨b', hb', h2⟩ := ha' η hη0
  refine ⟨b * b', R.mul_mem hb hb', ?_⟩
  have e : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  have hwb : w b ≤ M := by
    have : b = a - (a - b) := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact h1.le.trans (hη1.trans hM1)
  have hwa' : w a' ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  rw [e]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]
    calc w (a - b) * w a' ≤ w (a - b) * M := mul_le_mul' le_rfl hwa'
      _ < η * M := mul_lt_mul_of_pos_right h1 hM0
      _ = min ε 1 := hηM
      _ ≤ ε := min_le_left _ _
  · rw [map_mul]
    calc w b * w (a' - b') ≤ M * w (a' - b') := mul_le_mul' hwb le_rfl
      _ < M * η := mul_lt_mul_of_pos_left h2 hM0
      _ = min ε 1 := by rw [mul_comm]; exact hηM
      _ ≤ ε := min_le_left _ _

theorem inv_mem_closure (K : Subfield E) {a : E} (ha : a ∈ closure w K) : a⁻¹ ∈ closure w K := by
  by_cases h0 : a = 0
  · subst h0; simpa using subset_closure w _ K.zero_mem
  rw [mem_closure_iff] at *
  intro ε hε
  have hwa : 0 < w a := by simpa [pos_iff_ne_zero] using h0
  obtain ⟨b, hb, h1⟩ := ha (min (w a) (ε * w a ^ 2)) (lt_min hwa (mul_pos hε (pow_pos hwa 2)))
  have hba : w b = w a := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]; exact h1.trans_le (min_le_left _ _)
  have hb0 : b ≠ 0 := by intro hb0; rw [hb0, map_zero] at hba; exact hwa.ne' hba.symm
  refine ⟨b⁻¹, K.inv_mem hb, ?_⟩
  have e : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [e, map_div₀, map_mul, hba, Valuation.map_sub_swap]
  rw [div_lt_iff₀ (by positivity)]
  calc w (a - b) < ε * w a ^ 2 := h1.trans_le (min_le_right _ _)
    _ = ε * (w a * w a) := by ring

def closureSubring (R : Subring E) : Subring E where
  carrier := closure w R
  zero_mem' := subset_closure w _ R.zero_mem
  one_mem' := subset_closure w _ R.one_mem
  add_mem' := add_mem_closure w R
  neg_mem' := neg_mem_closure w R
  mul_mem' := mul_mem_closure w R

def closureSubfield (K : Subfield E) : Subfield E where
  toSubring := closureSubring w K.toSubring
  inv_mem' := fun _ ha => inv_mem_closure w K ha

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
