import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ChartSpanIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_linearIndepOverLevelField_decomposition {kk : Type u} [Field kk] (g : RankOneBase kk) (L : DiscreteSubfield g) (n : ℕ) (c : Fin n → g.Eb) (hc : ∀ i, g.vE (c i) ≤ 1) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (a : Fin n → Fin (m + 1) → g.Eb), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧
      LinearIndepOverLevelField L e ∧ (∀ i j, a i j ∈ L.E ∧ g.vE (a i j) ≤ 1) ∧ (∀ i, c i = ∑ j, a i j * e j) ∧
      (∀ j : Fin m, g.vE (e j.succ) < 1) ∧ ∀ i, g.vE (c i) < 1 → g.vE (a i 0) < 1 := by
  obtain ⟨m, e, a, he0, he, hE, ha, hca⟩ := integersSplitOverLevelIntegers kk g L n c hc
  choose l hlE0 hl using fun j : Fin m => g.full (e j.succ) (he j.succ)
  have hlE : ∀ j, l j ∈ L.E := fun j => L.le (hlE0 j)
  have hl1 : ∀ j, g.vE (l j) ≤ 1 := fun j => by
    have : l j = e j.succ - (e j.succ - l j) := by ring
    rw [this]; exact (g.vE.map_sub _ _).trans (max_le (he j.succ) (hl j).le)
  let e' : Fin (m + 1) → g.Eb := Fin.cons 1 (fun j => e j.succ - l j)
  let a' : Fin n → Fin (m + 1) → g.Eb := fun i =>
    Fin.cons (a i 0 + ∑ j : Fin m, a i j.succ * l j) (fun j => a i j.succ)
  have hsum : ∀ i, c i = ∑ j, a' i j * e' j := by
    intro i
    rw [hca i, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [e', a', Fin.cons_zero, Fin.cons_succ, he0, mul_one, mul_sub, Finset.sum_sub_distrib]
    ring
  have ha0 : ∀ i, a' i 0 ∈ L.E ∧ g.vE (a' i 0) ≤ 1 := by
    intro i
    simp only [a', Fin.cons_zero]
    refine ⟨add_mem (ha i 0).1 (sum_mem fun j _ => mul_mem (ha i j.succ).1 (hlE j)), ?_⟩
    refine g.vE.map_add_le (ha i 0).2 (g.vE.map_sum_le fun j _ => ?_)
    rw [map_mul]; exact mul_le_one' (ha i j.succ).2 (hl1 j)
  refine ⟨m, e', a', rfl, ?_, ?_, ?_, hsum, fun j => by simpa [e'] using hl j, ?_⟩
  · exact Fin.cases (by simp [e']) (fun j => by simpa [e'] using (hl j).le)
  · intro b hb hb0
    rw [Fin.sum_univ_succ] at hb0
    simp only [e', Fin.cons_zero, Fin.cons_succ, mul_one] at hb0
    have h1 : ∀ j, (Fin.cons (b 0 - ∑ j : Fin m, b j.succ * l j) (fun j => b j.succ) : Fin (m + 1) → g.Eb) j ∈ L.E :=
      Fin.cases (by simpa using sub_mem (hb 0) (sum_mem fun j _ => mul_mem (hb j.succ) (hlE j))) (fun j => by simpa using hb j.succ)
    have h2 : ∑ j, (Fin.cons (b 0 - ∑ j : Fin m, b j.succ * l j) (fun j => b j.succ) : Fin (m + 1) → g.Eb) j * e j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, he0, mul_one]
      rw [← hb0]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    have key := hE _ h1 h2
    have hs : ∀ j : Fin m, b j.succ = 0 := fun j => by simpa using key j.succ
    have h0 := key 0
    simp only [Fin.cons_zero, hs, zero_mul, Finset.sum_const_zero, sub_zero] at h0
    exact Fin.cases h0 hs
  · exact fun i => Fin.cases (ha0 i) (fun j => by simpa [a'] using ha i j.succ)
  · intro i hi
    have h : a' i 0 = c i + -∑ j : Fin m, a' i j.succ * e' j.succ := by
      rw [hsum i, Fin.sum_univ_succ]; simp [e']
    rw [h]
    refine g.vE.map_add_lt hi ?_
    rw [Valuation.map_neg]
    refine g.vE.map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    simp only [a', e', Fin.cons_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha i j.succ).2) (hl j)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.inclusion_uniformizerForm' (L : FunctionFieldForm g K) : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := L.inclusion_uniformizerForm

theorem exists_eq_sum_integerImage_of_eq_sum (L : FunctionFieldForm g K) {n : ℕ} (c : Fin n → g.Eb)
    (hc : ∀ p, g.vE (c p) ≤ 1) (u : Fin n → L.FormField) (y : L.FormField)
    (h : L.incl y = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p)) :
    ∃ b : Fin n → L.FormField, (∀ p, b p ∈ L.integerImage) ∧ (∀ p, g.vE (c p) < 1 → ∃ b' ∈ L.integerImage, b p = L.uniformizerForm * b') ∧
      y = ∑ p, b p * u p := by
  obtain ⟨m', e, a, he0, heb, hind, haE, hca, _, hlt⟩ := exists_linearIndepOverLevelField_decomposition g L.toDiscreteSubfieldOver n c hc
  choose a' ha' using fun i j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (a i j) (haE i j).1
  set z : Fin (m' + 1) → L.FormField := fun j => ∑ i, a' i j * u i with hz'
  have hz : ∀ j, L.incl (z j) = ∑ i, algebraMap g.Eb K (a i j) * L.incl (u i) := by
    intro j; simp only [hz', map_sum, map_mul, ha']
  have hy' : L.incl y = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j) := by
    rw [h]
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hca i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (z j - if j = 0 then y else 0) = 0 := by
    have h2 : ∀ j, algebraMap g.Eb K (e j) * L.incl (if j = 0 then y else 0) = if j = 0 then L.incl y else 0 := by
      intro j
      split_ifs with h
      · subst h; rw [he0, map_one, one_mul]
      · rw [map_zero, mul_zero]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← hy']
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_ite_eq']
    simp
  have h3 := linearIndepOverFieldFormOfLevelField kk g K L (m' + 1) e _ hind hrel 0
  simp only [if_true, sub_eq_zero] at h3
  refine ⟨fun i => a' i 0, fun i => ⟨a i 0, (haE i 0).1, (haE i 0).2, ha' i 0⟩, ?_, by rw [← h3]⟩
  intro p hp
  obtain ⟨t, htE, ht1, hat⟩ := L.unif (a p 0) (haE p 0).1 (hlt p hp)
  obtain ⟨b', hb'⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield t htE
  refine ⟨b', ⟨t, htE, ht1, hb'⟩, L.incl.injective ?_⟩
  rw [map_mul, ha', hb', L.inclusion_uniformizerForm', hat, map_mul]

end
end Desingularization.SemistableReduction.LevelIdeals
