import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FormFieldChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem sum_algebraMap_mul_inclusion_eq_of_coeff_eq_sum (L : FunctionFieldFormOver g B K) {N m : ℕ} (c : Fin N → g.Eb) (a : Fin N → Fin (m + 1) → g.Eb)
    (a' : Fin N → Fin (m + 1) → L.FormField) (ha' : ∀ p j, L.incl (a' p j) = algebraMap g.Eb K (a p j))
    (e : Fin (m + 1) → g.Eb) (hca : ∀ p, c p = ∑ j, a p j * e j) (u : Fin N → L.FormField) :
    ∑ p, algebraMap g.Eb K (c p) * L.incl (u p) = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ p, a' p j * u p) := by
  simp only [map_sum, map_mul, ha', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hca p, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

theorem exists_common_refinement_of_integer_combinations (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hL : LinearIndepOverFieldFormOverSubfield.{u}) (L : FunctionFieldFormOver g B K) {n n' : ℕ}
    (c : Fin n → g.Eb) (hc : ∀ p, g.vE (c p) ≤ 1) (u : Fin n → L.FormField)
    (d : Fin n' → g.Eb) (hd : ∀ q, g.vE (d q) ≤ 1) (w : Fin n' → L.FormField) (x : K)
    (hx1 : x = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p)) (hx2 : x = ∑ q, algebraMap g.Eb K (d q) * L.incl (w q)) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (U : Fin (m + 1) → L.FormField), (∀ j, g.vE (e j) ≤ 1) ∧
      x = ∑ j, algebraMap g.Eb K (e j) * L.incl (U j) ∧
      (∀ j, ∃ b : Fin n → L.FormField, (∀ p, b p ∈ L.integerImage) ∧ U j = ∑ p, b p * u p) ∧
      (∀ j, ∃ b : Fin n' → L.FormField, (∀ q, b q ∈ L.integerImage) ∧ U j = ∑ q, b q * w q) := by
  set C : Fin (n + n') → g.Eb := Fin.append c d with hC
  have hCb : ∀ i, g.vE (C i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun p => ?_) (fun q => ?_) i
    · rw [hC, Fin.append_left]
      exact hc p
    · rw [hC, Fin.append_right]
      exact hd q
  obtain ⟨m, e, a, he0, heb, hind, haE, hca⟩ := hS kk g B L.toDiscreteSubfieldOver (n + n') C hCb
  choose a' ha' using fun i j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (a i j) (haE i j).1
  have hOst : ∀ i j, a' i j ∈ L.integerImage := fun i j => ⟨a i j, (haE i j).1, (haE i j).2, ha' i j⟩
  set U : Fin (m + 1) → L.FormField := fun j => ∑ p, a' (Fin.castAdd n' p) j * u p with hU
  set W : Fin (m + 1) → L.FormField := fun j => ∑ q, a' (Fin.natAdd n q) j * w q with hW
  have h1 : x = ∑ j, algebraMap g.Eb K (e j) * L.incl (U j) := by
    rw [hx1]
    refine sum_algebraMap_mul_inclusion_eq_of_coeff_eq_sum L c (fun p => a (Fin.castAdd n' p)) (fun p => a' (Fin.castAdd n' p)) (fun p j => ha' _ j) e
      (fun p => ?_) u
    rw [← hca, hC, Fin.append_left]
  have h2 : x = ∑ j, algebraMap g.Eb K (e j) * L.incl (W j) := by
    rw [hx2]
    refine sum_algebraMap_mul_inclusion_eq_of_coeff_eq_sum L d (fun q => a (Fin.natAdd n q)) (fun q => a' (Fin.natAdd n q)) (fun q j => ha' _ j) e
      (fun q => ?_) w
    rw [← hca, hC, Fin.append_right]
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (U j - W j) = 0 := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← h1, ← h2, sub_self]
  have hUW : ∀ j, U j - W j = 0 := hL kk g B K L (m + 1) e _ hind hrel
  refine ⟨m, e, U, heb, h1, fun j => ⟨fun p => a' (Fin.castAdd n' p) j, fun p => hOst _ _, rfl⟩,
    fun j => ⟨fun q => a' (Fin.natAdd n q) j, fun q => hOst _ _, ?_⟩⟩
  rw [sub_eq_zero.mp (hUW j)]

end

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
