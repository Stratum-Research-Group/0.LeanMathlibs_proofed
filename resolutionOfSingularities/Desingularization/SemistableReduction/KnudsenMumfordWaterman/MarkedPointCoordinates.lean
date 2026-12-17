import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem finiteCone_zero_mem {r : ℕ} (S : Finset (RatVec r)) : (0 : RatVec r) ∈ finiteCone S :=
  ⟨0, fun _ => le_refl _, by simp⟩

theorem add_mem_finiteCone_of_mem_of_mem {r : ℕ} {S : Finset (RatVec r)} {x y : RatVec r} (hx : x ∈ finiteCone S) (hy : y ∈ finiteCone S) :
    x + y ∈ finiteCone S := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, fun v => add_nonneg (ha v) (hb v), by simp [add_smul, sum_add_distrib]⟩

theorem smul_mem_finiteCone_of_nonneg {r : ℕ} {S : Finset (RatVec r)} {x : RatVec r} {t : ℚ} (ht : 0 ≤ t) (hx : x ∈ finiteCone S) :
    t • x ∈ finiteCone S := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨t • a, fun v => mul_nonneg ht (ha v), by simp [smul_sum, mul_smul]⟩

theorem mem_finiteCone_of_mem_finset {r : ℕ} {S : Finset (RatVec r)} {v : RatVec r} (hv : v ∈ S) : v ∈ finiteCone S := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, fun w => by simp only []; split_ifs <;> norm_num, ?_⟩
  rw [sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hv h

theorem sum_mem_finiteCone {r : ℕ} {S : Finset (RatVec r)} {ι : Type*} (T : Finset ι) (f : ι → RatVec r)
    (h : ∀ i ∈ T, f i ∈ finiteCone S) : ∑ i ∈ T, f i ∈ finiteCone S := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using finiteCone_zero_mem S
  | insert j T hj ih =>
    rw [sum_insert hj]
    exact add_mem_finiteCone_of_mem_of_mem (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem finiteCone_subset_of_forall_mem {r : ℕ} {S T : Finset (RatVec r)} (h : ∀ v ∈ T, v ∈ finiteCone S) : finiteCone T ⊆ finiteCone S := by
  rintro x ⟨a, ha, hx⟩
  rw [hx]
  exact sum_mem_finiteCone T _ fun v hv => smul_mem_finiteCone_of_nonneg (ha v) (h v hv)

theorem finiteCone_mono_of_subset_finset {r : ℕ} {S T : Finset (RatVec r)} (h : T ⊆ S) : finiteCone T ⊆ finiteCone S :=
  finiteCone_subset_of_forall_mem fun _ hv => mem_finiteCone_of_mem_finset (h hv)

theorem halfOpenBox_subset_finiteCone {r : ℕ} {S : Finset (RatVec r)} : halfOpenBox S ⊆ finiteCone S := by
  rintro x ⟨a, ha, hx⟩
  exact ⟨a, fun v => (ha v).1, hx⟩

theorem coeffs_eq_of_sum_smul_eq_of_isLinearIndep {r : ℕ} {ρ : Finset (RatVec r)} (hρ : IsLinearIndep ρ) {f f' : RatVec r → ℚ}
    (h : ∑ a ∈ ρ, f a • a = ∑ a ∈ ρ, f' a • a) : ∀ a ∈ ρ, f a = f' a := by
  have h0 : ∑ a ∈ ρ, (f a - f' a) • a = 0 := by simp [sub_smul, sum_sub_distrib, h]
  have h1 := linearIndepOn_finset_iff.1 hρ (fun a => f a - f' a) (by simpa using h0)
  intro a ha
  have := h1 a ha
  linarith

theorem exists_linearForm_eq_on_of_isLinearIndep {r : ℕ} {ρ : Finset (RatVec r)} (hρ : IsLinearIndep ρ) (f : RatVec r → ℚ) :
    ∃ m : LinearForm r, ∀ a ∈ ρ, m a = f a := by
  let B := Module.Basis.extend hρ
  refine ⟨B.constr ℚ (fun b => f (b : RatVec r)), ?_⟩
  intro a ha
  have hmem : a ∈ hρ.extend (Set.subset_univ _) := hρ.subset_extend _ (mem_coe.2 ha)
  have h1 : B ⟨a, hmem⟩ = a := Module.Basis.extend_apply_self hρ ⟨a, hmem⟩
  rw [← h1, Module.Basis.constr_basis, h1]

theorem markedPointOf_mem_inter_halfOpenBox_of_marks {n : ℕ} {r : Fin n → ℕ} (M : CellFamily n r) (i : Fin n) (ρ : Finset (RatVec (r i)))
    (h : Marks M i ρ) : markedPointOf M i ρ ∈ M i ∩ halfOpenBox ρ := by
  unfold markedPointOf Marks at *
  rw [dif_pos h]
  exact h.some_mem

theorem markedPointOf_eq_zero_of_not_marks {n : ℕ} {r : Fin n → ℕ} (M : CellFamily n r) (i : Fin n) (ρ : Finset (RatVec (r i)))
    (h : ¬ Marks M i ρ) : markedPointOf M i ρ = 0 := by
  unfold markedPointOf Marks at *
  rw [dif_neg h]

theorem markedPointOf_mem_finiteCone {n : ℕ} {r : Fin n → ℕ} (M : CellFamily n r) (i : Fin n) (ρ : Finset (RatVec (r i))) :
    markedPointOf M i ρ ∈ finiteCone ρ := by
  by_cases h : Marks M i ρ
  · exact halfOpenBox_subset_finiteCone (markedPointOf_mem_inter_halfOpenBox_of_marks M i ρ h).2
  · rw [markedPointOf_eq_zero_of_not_marks M i ρ h]
    exact finiteCone_zero_mem ρ

theorem coords_support_and_repr_of_mem_finiteCone (hCo : SimplexCoordsAreCoords) (hMemConeIffSupportSubset : MemConeIffSupportSubset) {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible)
    {i : Fin n} {ρ : Finset (RatVec (r i))} (hρ : D.s.IsSimplex i ρ) {p : RatVec (r i)} (hp : p ∈ finiteCone ρ) :
    (∀ a, a ∉ ρ → D.coords i p a = 0) ∧ p = ∑ a ∈ ρ, D.coords i p a • a ∧ (∀ a, 0 ≤ D.coords i p a) := by
  have hρA : ρ ⊆ D.s.A i := hρ.1
  have hpσ : p ∈ D.X.cellCone i := by
    rw [← hD.st.gen i]
    exact finiteCone_mono_of_subset_finset hρA hp
  have hc := hCo n r D hD i p hpσ
  have hsupp := (hMemConeIffSupportSubset (r i) (D.s.A i) ρ (D.s.w i) p (D.coords i p) (hD.simp i) hc hρ).1 hp
  have hoff : ∀ a, a ∉ ρ → D.coords i p a = 0 :=
    fun a ha => le_antisymm (not_lt.1 fun h => ha (hsupp a h)) (hc.1 a)
  refine ⟨hoff, ?_, hc.1⟩
  calc p = ∑ a ∈ D.s.A i, D.coords i p a • a := hc.2.2.2
    _ = ∑ a ∈ ρ, D.coords i p a • a := (sum_subset hρA (fun a _ ha => by rw [hoff a ha, zero_smul])).symm

end Desingularization.SemistableReduction.RationalConeComplexes
