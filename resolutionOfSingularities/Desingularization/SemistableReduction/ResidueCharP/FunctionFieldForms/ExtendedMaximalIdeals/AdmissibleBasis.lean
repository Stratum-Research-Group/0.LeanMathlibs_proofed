import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} (L : DiscreteSubfield g)

def MemIntegralSpan {m : ℕ} (e : Fin (m + 1) → g.Eb) (x : g.Eb) : Prop :=
  ∃ a : Fin (m + 1) → g.Eb, (∀ j, a j ∈ L.E ∧ g.vE (a j) ≤ 1) ∧ x = ∑ j, a j * e j

def IsAdmissibleBasis {m : ℕ} (e : Fin (m + 1) → g.Eb) : Prop :=
  e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧ LinearIndepOverLevelField L e

omit L in
theorem sum_mul_update_eq {N : ℕ} (w e : Fin N → g.Eb) (j1 : Fin N) (c : g.Eb) :
    ∑ j, w j * Function.update e j1 c j = ∑ j, w j * e j + w j1 * (c - e j1) := by
  have h : ∀ j, w j * Function.update e j1 c j = w j * e j + (if j = j1 then w j1 * (c - e j1) else 0) := by
    intro j
    by_cases hj : j = j1
    · subst hj; simp only [Function.update_self, if_true]; ring
    · simp only [Function.update_of_ne hj, hj, if_false, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem isAdmissibleBasis_snoc {m : ℕ} {e : Fin (m + 1) → g.Eb} (he : IsAdmissibleBasis L e) {c : g.Eb} (hc : g.vE c ≤ 1)
    (hnot : ¬ ∃ a : Fin (m + 1) → g.Eb, (∀ j, a j ∈ L.E) ∧ c = ∑ j, a j * e j) :
    IsAdmissibleBasis L (Fin.snoc e c : Fin (m + 1 + 1) → g.Eb) ∧ MemIntegralSpan L (Fin.snoc e c : Fin (m + 1 + 1) → g.Eb) c ∧
      ∀ x, MemIntegralSpan L e x → MemIntegralSpan L (Fin.snoc e c : Fin (m + 1 + 1) → g.Eb) x := by
  have hind : LinearIndepOverLevelField L (Fin.snoc e c : Fin (m + 1 + 1) → g.Eb) := by
    intro d hd hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hl : d (Fin.last _) = 0 := by
      by_contra hne
      apply hnot
      refine ⟨fun i => -(d i.castSucc) / d (Fin.last _), fun i => L.E.div_mem (L.E.neg_mem (hd _)) (hd _), ?_⟩
      calc c = (1 / d (Fin.last _)) * (d (Fin.last _) * c) := by
              rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
        _ = (1 / d (Fin.last _)) * (-(∑ i, d i.castSucc * e i)) := by
              rw [eq_neg_of_add_eq_zero_right hsum]
        _ = _ := by
              rw [← Finset.sum_neg_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
    rw [hl, zero_mul, add_zero] at hsum
    have h0 := he.2.2 _ (fun i => hd _) hsum
    intro j
    induction j using Fin.lastCases with
    | last => exact hl
    | cast i => exact h0 i
  refine ⟨⟨?_, ?_, hind⟩, ?_, ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact he.1
  · intro j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hc
    | cast i => rw [Fin.snoc_castSucc]; exact he.2.1 i
  · refine ⟨(Fin.snoc (fun _ => (0 : g.Eb)) 1 : Fin (m + 1 + 1) → g.Eb), fun j => ?_, ?_⟩
    · induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨L.E.one_mem, (map_one g.vE).le⟩
      | cast i => rw [Fin.snoc_castSucc]; exact ⟨L.E.zero_mem, by simp⟩
    · rw [Fin.sum_univ_castSucc]; simp
  · rintro x ⟨b, hb, hx⟩
    refine ⟨(Fin.snoc b 0 : Fin (m + 1 + 1) → g.Eb), fun j => ?_, ?_⟩
    · induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨L.E.zero_mem, by simp⟩
      | cast i => rw [Fin.snoc_castSucc]; exact hb i
    · rw [Fin.sum_univ_castSucc]; simp [hx]

theorem exists_ne_zero_one_lt_valuation_max_coeff {m : ℕ} {e : Fin (m + 1) → g.Eb} (he : IsAdmissibleBasis L e) {c : g.Eb} (hc : g.vE c ≤ 1)
    (a : Fin (m + 1) → g.Eb) (hca : c = ∑ j, a j * e j) (hsmall : ¬ ∀ j, g.vE (a j) ≤ 1) :
    ∃ j1, j1 ≠ 0 ∧ (∀ j, g.vE (a j) ≤ g.vE (a j1)) ∧ 1 < g.vE (a j1) := by
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => g.vE (a j)) Finset.univ_nonempty
  have hgt : 1 < g.vE (a j0) := by
    push_neg at hsmall
    obtain ⟨j, hj⟩ := hsmall
    exact lt_of_lt_of_le hj (hj0 j (Finset.mem_univ _))
  by_cases hex : ∃ j1, j1 ≠ 0 ∧ g.vE (a j1) = g.vE (a j0)
  · obtain ⟨j1, h1, h2⟩ := hex
    exact ⟨j1, h1, fun j => h2 ▸ hj0 j (Finset.mem_univ _), h2 ▸ hgt⟩
  · exfalso
    push_neg at hex
    have hlt : ∀ i : Fin m, g.vE (a i.succ * e i.succ) < g.vE (a j0) := fun i => by
      rw [map_mul]
      calc g.vE (a i.succ) * g.vE (e i.succ) ≤ g.vE (a i.succ) :=
            mul_le_of_le_one_right zero_le (he.2.1 _)
        _ < g.vE (a j0) := lt_of_le_of_ne (hj0 _ (Finset.mem_univ _)) (hex _ (Fin.succ_ne_zero i))
    have hrest : g.vE (∑ i : Fin m, a i.succ * e i.succ) < g.vE (a j0) :=
      g.vE.map_sum_lt (ne_of_gt (lt_trans zero_lt_one hgt)) (fun i _ => hlt i)
    have ha0 : g.vE (a 0) = g.vE (a j0) := by
      by_cases hj : j0 = 0
      · rw [hj]
      · exact absurd rfl (hex j0 hj)
    rw [hca, Fin.sum_univ_succ, he.1, mul_one, g.vE.map_add_eq_of_lt_left (by rw [ha0]; exact hrest), ha0] at hc
    exact not_lt.mpr hc hgt

end

end Desingularization.SemistableReduction.LevelIdeals
