import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem add_mem_finiteCone_of_mem {r : ℕ} {T : Finset (RatVec r)} {x y : RatVec r} (hx : x ∈ finiteCone T) (hy : y ∈ finiteCone T) :
    x + y ∈ finiteCone T := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, fun v => add_nonneg (ha v) (hb v), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem smul_mem_finiteCone {r : ℕ} {T : Finset (RatVec r)} {x : RatVec r} {t : ℚ} (ht : 0 ≤ t) (hx : x ∈ finiteCone T) :
    t • x ∈ finiteCone T := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun v => t * a v, fun v => mul_nonneg ht (ha v), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => smul_smul _ _ _

theorem self_mem_finiteCone_of_mem {r : ℕ} {T : Finset (RatVec r)} {v : RatVec r} (hv : v ∈ T) : v ∈ finiteCone T := by
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, hv]

theorem sum_smul_mem_finiteCone {r r' : ℕ} (S : Finset (RatVec r)) (T : Finset (RatVec r')) (f : RatVec r → RatVec r')
    (hf : ∀ v ∈ S, f v ∈ finiteCone T) (a : RatVec r → ℚ) (ha : ∀ v, 0 ≤ a v) :
    ∑ v ∈ S, a v • f v ∈ finiteCone T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ => le_refl _, by simp⟩
  | insert v S hv ih =>
    rw [Finset.sum_insert hv]
    exact add_mem_finiteCone_of_mem (smul_mem_finiteCone (ha v) (hf v (Finset.mem_insert_self _ _)))
      (ih (fun w hw => hf w (Finset.mem_insert_of_mem hw)))

theorem mem_finiteCone_of_subset {r : ℕ} {S T : Finset (RatVec r)} (h : S ⊆ T) {x : RatVec r} (hx : x ∈ finiteCone S) :
    x ∈ finiteCone T := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact sum_smul_mem_finiteCone S T (fun v => v) (fun v hv => self_mem_finiteCone_of_mem (h hv)) a ha

theorem map_mem_finiteCone_of_map_mem {r r' : ℕ} {S : Finset (RatVec r)} {T : Finset (RatVec r')} (f : RatVec r →ₗ[ℚ] RatVec r')
    (hf : ∀ v ∈ S, f v ∈ T) {x : RatVec r} (hx : x ∈ finiteCone S) : f x ∈ finiteCone T := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [map_sum]
  simp only [map_smul]
  exact sum_smul_mem_finiteCone S T f (fun v hv => self_mem_finiteCone_of_mem (hf v hv)) a ha

theorem mem_finiteCone_of_mem_halfOpenBox {r : ℕ} {S : Finset (RatVec r)} {x : RatVec r} (hx : x ∈ halfOpenBox S) : x ∈ finiteCone S := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a, fun v => (ha v).1, rfl⟩

end Desingularization.SemistableReduction.RationalConeComplexes
