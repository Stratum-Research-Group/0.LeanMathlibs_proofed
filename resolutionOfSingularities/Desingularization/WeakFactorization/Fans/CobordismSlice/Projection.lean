import Desingularization.WeakFactorization.Fans.Defs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

section
variable {d : ℕ}

theorem mem_cone {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v := by
  exact Iff.rfl

theorem zero_mem_cone (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s := by
  rw [mem_cone]
  exact ⟨0, fun _ => le_rfl, by simp⟩

theorem add_mem_cone {s : Finset (Fin d → ℤ)} {x y : Fin d → ℚ} (hx : x ∈ rationalCone s) (hy : y ∈ rationalCone s) :
    x + y ∈ rationalCone s := by
  rw [mem_cone] at hx hy ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  refine ⟨c + c', fun v => add_nonneg (hc v) (hc' v), ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

theorem smul_mem_cone {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} (hx : x ∈ rationalCone s) {t : ℚ} (ht : 0 ≤ t) :
    t • x ∈ rationalCone s := by
  rw [mem_cone] at hx ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  simp [Finset.smul_sum, mul_smul]

theorem cast_mem_cone {s : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (h : v ∈ s) : toRatVec v ∈ rationalCone s := by
  rw [mem_cone]
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, h]

theorem sum_mem_cone {ι : Type*} {s : Finset (Fin d → ℤ)} (I : Finset ι) (f : ι → Fin d → ℚ)
    (h : ∀ i ∈ I, f i ∈ rationalCone s) : ∑ i ∈ I, f i ∈ rationalCone s := by
  revert h
  refine Finset.induction_on I ?_ ?_
  · intro _
    simpa using zero_mem_cone s
  · intro a J ha ih h
    rw [Finset.sum_insert ha]
    exact add_mem_cone (h a (Finset.mem_insert_self a J)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cone_mono {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  rw [mem_cone] at hx ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => if v ∈ s then c v else 0, fun v => by dsimp only; split_ifs <;> first | exact hc v | exact le_rfl, ?_⟩
  calc ∑ v ∈ s, c v • toRatVec v = ∑ v ∈ s, (if v ∈ s then c v else 0) • toRatVec v :=
        Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    _ = ∑ v ∈ t, (if v ∈ s then c v else 0) • toRatVec v :=
        Finset.sum_subset h fun v _ hv => by rw [if_neg hv, zero_smul]

theorem cone_empty : rationalCone (∅ : Finset (Fin d → ℤ)) = {0} := by
  ext x
  rw [mem_cone, Set.mem_singleton_iff]
  simp only [Finset.sum_empty]
  exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨0, fun _ => le_rfl, hx⟩⟩

theorem exists_face_pos_coefficients {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} (hx : x ∈ rationalCone s) :
    ∃ τ ⊆ s, ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ (∀ v ∈ τ, 0 < c v) ∧ x = ∑ v ∈ τ, c v • toRatVec v := by
  rw [mem_cone] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨s.filter (fun v => 0 < c v), Finset.filter_subset _ _, c, hc, fun v hv => (Finset.mem_filter.1 hv).2, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · rw [le_antisymm (not_lt.1 hv) (hc v), zero_smul]

theorem exists_pos_add_smul_mem_cone {τ : Finset (Fin d → ℤ)} (c e : (Fin d → ℤ) → ℚ) (hc : ∀ v ∈ τ, 0 < c v) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, |t| ≤ ε →
      ∑ v ∈ τ, c v • toRatVec v + t • ∑ v ∈ τ, e v • toRatVec v ∈ rationalCone τ := by
  set M : ℚ := ∑ v ∈ τ, |e v| / c v with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun v hv => div_nonneg (abs_nonneg _) (hc v hv).le
  refine ⟨1 / (M + 1), by positivity, fun t ht => ?_⟩
  have key : ∀ v ∈ τ, 0 ≤ c v + t * e v := by
    intro v hv
    have hcv := hc v hv
    have h1 : |e v| / c v ≤ M :=
      Finset.single_le_sum (f := fun w => |e w| / c w) (fun w hw => div_nonneg (abs_nonneg _) (hc w hw).le) hv
    have h2 : |e v| ≤ M * c v := by rwa [div_le_iff₀ hcv] at h1
    have h3 : |t| * (M + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at ht
    have h4 : |t * e v| ≤ c v := by
      rw [abs_mul]
      nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.2 h2), mul_nonneg hcv.le (sub_nonneg.2 h3),
        mul_nonneg (abs_nonneg t) hcv.le]
    have h5 := neg_abs_le (t * e v)
    linarith
  rw [mem_cone]
  refine ⟨fun v => if v ∈ τ then c v + t * e v else 0, fun v => ?_, ?_⟩
  · dsimp only
    split_ifs with hv
    · exact key v hv
    · exact le_rfl
  · rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    dsimp only
    rw [if_pos hv, add_smul, mul_smul]

theorem coeff_eq_zero_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V] {s : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → V}
    (h : LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => f v)) (c : (Fin d → ℤ) → ℚ)
    (hc : ∑ v ∈ s, c v • f v = 0) : ∀ v ∈ s, c v = 0 := by
  intro v hv
  have h0 : ∑ i : (s : Set (Fin d → ℤ)), c i • f i = 0 :=
    (Finset.sum_finset_coe (fun w => c w • f w) s).trans hc
  exact Fintype.linearIndependent_iff.1 h (fun w => c w) h0 ⟨v, hv⟩

theorem coeff_eq_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V] {s : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → V}
    (h : LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => f v)) (c c' : (Fin d → ℤ) → ℚ)
    (hc : ∑ v ∈ s, c v • f v = ∑ v ∈ s, c' v • f v) : ∀ v ∈ s, c v = c' v := by
  have hz := coeff_eq_zero_of_linearIndependent h (fun w => c w - c' w)
    (by simp only [sub_smul, Finset.sum_sub_distrib, hc, sub_self])
  intro v hv
  have h1 : c v - c' v = 0 := hz v hv
  exact sub_eq_zero.1 h1

theorem exists_relation_of_not_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V] {s : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → V}
    (h : ¬ LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => f v)) :
    ∃ c : (Fin d → ℤ) → ℚ, ∑ v ∈ s, c v • f v = 0 ∧ ∃ v ∈ s, c v ≠ 0 := by
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h
  refine ⟨fun w => if hw : w ∈ s then g ⟨w, hw⟩ else 0, ?_, i.1, i.2, ?_⟩
  · calc ∑ v ∈ s, (if hw : v ∈ s then g ⟨v, hw⟩ else 0) • f v
          = ∑ j : (s : Set (Fin d → ℤ)), (if hw : (j : Fin d → ℤ) ∈ s then g ⟨j, hw⟩ else 0) • f j :=
            (Finset.sum_finset_coe (fun w => (if hw : w ∈ s then g ⟨w, hw⟩ else 0) • f w) s).symm
      _ = ∑ j : (s : Set (Fin d → ℤ)), g j • f j :=
            Finset.sum_congr rfl fun j _ => by rw [dif_pos (show (j : Fin d → ℤ) ∈ s from j.2)]
      _ = 0 := hg
  · show (if hw : (i : Fin d → ℤ) ∈ s then g ⟨i, hw⟩ else 0) ≠ 0
    rw [dif_pos (show (i : Fin d → ℤ) ∈ s from i.2)]
    exact hi

end

section
variable {m : ℕ}

def projectionLinearMap : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun := projRat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def heightLinearMap : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ where
  toFun := heightCoord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem projectionLinearMap_apply (x : Fin (m + 1) → ℚ) : (projectionLinearMap : (Fin (m + 1) → ℚ) →ₗ[ℚ] _) x = projRat x := rfl
@[simp] theorem heightLinearMap_apply (x : Fin (m + 1) → ℚ) : (heightLinearMap : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ) x = heightCoord x := rfl

theorem projection_add (x y : Fin (m + 1) → ℚ) : projRat (x + y) = projRat x + projRat y := rfl
theorem projection_sub (x y : Fin (m + 1) → ℚ) : projRat (x - y) = projRat x - projRat y := rfl
theorem projection_smul (t : ℚ) (x : Fin (m + 1) → ℚ) : projRat (t • x) = t • projRat x := rfl
theorem height_add (x y : Fin (m + 1) → ℚ) : heightCoord (x + y) = heightCoord x + heightCoord y := rfl
theorem height_sub (x y : Fin (m + 1) → ℚ) : heightCoord (x - y) = heightCoord x - heightCoord y := rfl
theorem height_smul (t : ℚ) (x : Fin (m + 1) → ℚ) : heightCoord (t • x) = t * heightCoord x := rfl

theorem projection_sum {ι : Type*} (I : Finset ι) (f : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ I, f i) = ∑ i ∈ I, projRat (f i) := by
  funext j
  simp [projRat, Finset.sum_apply]

theorem height_sum {ι : Type*} (I : Finset ι) (f : ι → Fin (m + 1) → ℚ) :
    heightCoord (∑ i ∈ I, f i) = ∑ i ∈ I, heightCoord (f i) := by
  simp [heightCoord, Finset.sum_apply]

theorem projection_vertical : projRat (vertical : Fin (m + 1) → ℚ) = 0 := by
  funext i
  simp [projRat, vertical, (Fin.castSucc_lt_last i).ne]

theorem height_vertical : heightCoord (vertical : Fin (m + 1) → ℚ) = 1 := by
  simp [heightCoord, vertical]

theorem eq_height_smul_vertical {x : Fin (m + 1) → ℚ} (h : projRat x = 0) : x = heightCoord x • vertical := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [heightCoord, vertical]
  · have hj := congrFun h j
    simp only [projRat, Pi.zero_apply] at hj
    simp [vertical, (Fin.castSucc_lt_last j).ne, hj]

theorem eq_add_smul_vertical {x y : Fin (m + 1) → ℚ} (h : projRat x = projRat y) : x = y + (heightCoord x - heightCoord y) • vertical := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [heightCoord, vertical]
  · have hj := congrFun h j
    simp only [projRat] at hj
    simp [vertical, (Fin.castSucc_lt_last j).ne, hj]

theorem projection_cast (v : Fin (m + 1) → ℤ) : projRat (toRatVec v) = toRatVec (projInt v) := rfl

theorem sum_eq_of_projection_eq {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) (c c' : (Fin (m + 1) → ℤ) → ℚ)
    (he : projRat (∑ v ∈ σ, c v • toRatVec v) = projRat (∑ v ∈ σ, c' v • toRatVec v)) :
    ∑ v ∈ σ, c v • toRatVec v = ∑ v ∈ σ, c' v • toRatVec v := by
  have hc := coeff_eq_of_linearIndependent (f := fun v => projRat (toRatVec v)) h c c'
    (by simpa only [projection_sum, projection_smul] using he)
  exact Finset.sum_congr rfl fun v hv => by rw [hc v hv]

end

end Desingularization.WeakFactorization.Fans.CobordismSlice
