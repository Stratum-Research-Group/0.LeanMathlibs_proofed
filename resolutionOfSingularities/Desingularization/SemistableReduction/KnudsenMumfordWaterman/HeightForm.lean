import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

variable {n : ℕ} {r : Fin n → ℕ}

theorem finiteCone_mono {k : ℕ} {S T : Finset (RatVec k)} (h : S ⊆ T) : finiteCone S ⊆ finiteCone T := by
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun v => if v ∈ S then a v else 0, fun v => by simp only []; split_ifs <;> simp [ha v], ?_⟩
  have := Finset.sum_subset h (f := fun v => (if v ∈ S then a v else 0) • v) (fun v _ hv => by simp [hv])
  rw [← this]
  exact Finset.sum_congr rfl fun v hv => by simp [hv]

theorem halfOpenBox_subset_finiteCone {k : ℕ} {S : Finset (RatVec k)} : halfOpenBox S ⊆ finiteCone S := by
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, fun v => (ha v).1, rfl⟩

theorem isPointed_points {X : RationalConeComplex n r} {s : WeightedPointConfig n r} (hs : s.IsAdapted X) (i : Fin n) : IsPointed (s.A i) := by
  refine ⟨X.l i, fun a ha => ?_⟩
  rw [(hs.mem i a ha).2.2]
  have := hs.cpos
  exact_mod_cast (by omega : 0 < s.c)

theorem level_pos {X : RationalConeComplex n r} {s : WeightedPointConfig n r} (hs : s.IsAdapted X) : (0 : ℚ) < s.c := by
  have := hs.cpos
  exact_mod_cast (by omega : 0 < s.c)

theorem coords_nonneg (D : SubdivisionStepData n r) (i : Fin n) (p a : RatVec (r i)) : 0 ≤ D.coords i p a := by
  unfold SubdivisionStepData.coords coordsOf
  split_ifs with h
  · exact h.choose_spec.1 a
  · exact le_rfl

theorem coords_eq_zero_of_not_mem (D : SubdivisionStepData n r) (i : Fin n) (p a : RatVec (r i)) (ha : a ∉ D.s.A i) : D.coords i p a = 0 := by
  unfold SubdivisionStepData.coords coordsOf
  split_ifs with h
  · exact h.choose_spec.2.1 a ha
  · rfl

theorem markedCoeff_nonneg (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) : 0 ≤ D.markedCoeff i p := by
  unfold SubdivisionStepData.markedCoeff SubdivisionStepData.markedCoeffOn
  split_ifs with h
  · exact Finset.le_inf' _ _ (fun b _ => div_nonneg (coords_nonneg D i p b) (coords_nonneg D i _ b))
  · exact le_rfl

theorem residualCoeff_nonneg (D : SubdivisionStepData n r) (i : Fin n) (p a : RatVec (r i)) : 0 ≤ D.residualCoeff i p a := by
  unfold SubdivisionStepData.residualCoeff
  rcases (coords_nonneg D i (D.markedPoint i (D.support i p)) a).lt_or_eq with h | h
  · have haA : a ∈ D.s.A i := by
      by_contra hh
      rw [coords_eq_zero_of_not_mem D i _ a hh] at h
      exact lt_irrefl _ h
    have has : a ∈ D.support i (D.markedPoint i (D.support i p)) := Finset.mem_filter.mpr ⟨haA, h⟩
    have hle : D.markedCoeff i p ≤ D.coords i p a / D.coords i (D.markedPoint i (D.support i p)) a := by
      unfold SubdivisionStepData.markedCoeff SubdivisionStepData.markedCoeffOn
      rw [dif_pos ⟨a, has⟩]
      exact Finset.inf'_le _ has
    rw [le_div_iff₀ h] at hle
    linarith
  · rw [← h, mul_zero, sub_zero]
    exact coords_nonneg D i p a

theorem markedPoint_mem_finiteCone (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) : D.markedPoint i ρ ∈ finiteCone ρ := by
  unfold SubdivisionStepData.markedPoint markedPointOf
  split_ifs with h
  · exact halfOpenBox_subset_finiteCone h.some_mem.2
  · exact ⟨0, fun _ => le_rfl, by simp⟩

theorem markedPoint_mem_marking_and_halfOpenBox (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) (h0 : D.markedPoint i ρ ≠ 0) :
    D.markedPoint i ρ ∈ D.M i ∧ D.markedPoint i ρ ∈ halfOpenBox ρ := by
  revert h0
  unfold SubdivisionStepData.markedPoint markedPointOf
  split_ifs with h
  · exact fun _ => h.some_mem
  · exact fun h0 => absurd rfl h0

theorem isCoordinates_coords (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hsimp : D.s.IsSimplicial) {i : Fin n}
    {p : RatVec (r i)} (hp : p ∈ finiteCone (D.s.A i)) : IsCoordinates (D.s.A i) (D.s.w i) p (D.coords i p) := by
  have h := (hExistsUniqueCoordinates _ _ _ _ (isPointed_points hst i) (hsimp i) hp).exists
  unfold SubdivisionStepData.coords coordsOf
  rw [dif_pos h]
  exact h.choose_spec

theorem eq_markedCoeff_smul_add_sum (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hsimp : D.s.IsSimplicial) {i : Fin n}
    {p : RatVec (r i)} (hp : p ∈ finiteCone (D.s.A i)) :
    p = D.markedCoeff i p • D.markedPoint i (D.support i p) + ∑ a ∈ D.s.A i, D.residualCoeff i p a • a := by
  have hsA : D.support i p ⊆ D.s.A i := Finset.filter_subset _ _
  have hμ : D.markedPoint i (D.support i p) ∈ finiteCone (D.s.A i) := finiteCone_mono hsA (markedPoint_mem_finiteCone D i _)
  have e1 := (isCoordinates_coords hExistsUniqueCoordinates hst hsimp hp).2.2.2
  have e2 := (isCoordinates_coords hExistsUniqueCoordinates hst hsimp hμ).2.2.2
  simp only [SubdivisionStepData.residualCoeff, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
  rw [← e1, ← e2]
  abel

theorem exists_heightForm_eq_level_mul_sum {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) {i : Fin n} {p : RatVec (r i)} (hp : p ∈ finiteCone (D.s.A i)) :
    ∃ a : RatVec (r i) → ℚ, (∀ v, 0 ≤ a v) ∧ p = ∑ v ∈ D.s.A i, a v • v ∧
      D.X.l i p = D.s.c * ∑ v ∈ D.s.A i, a v := by
  obtain ⟨a, ha, rfl⟩ := hp
  refine ⟨a, ha, rfl, ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, smul_eq_mul, (hst.mem i v hv).2.2, mul_comm]

theorem heightForm_nonneg {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) {i : Fin n} {p : RatVec (r i)} (hp : p ∈ finiteCone (D.s.A i)) :
    0 ≤ D.X.l i p := by
  obtain ⟨a, ha, -, hl⟩ := exists_heightForm_eq_level_mul_sum hst hp
  rw [hl]
  exact mul_nonneg (level_pos hst).le (Finset.sum_nonneg fun v _ => ha v)

theorem heightForm_pos {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) {i : Fin n} {p : RatVec (r i)} (hp : p ∈ finiteCone (D.s.A i))
    (h0 : p ≠ 0) : 0 < D.X.l i p := by
  obtain ⟨a, ha, hpa, hl⟩ := exists_heightForm_eq_level_mul_sum hst hp
  rcases (heightForm_nonneg hst hp).lt_or_eq with h | h
  · exact h
  · exfalso
    apply h0
    rw [hl] at h
    have hs : ∑ v ∈ D.s.A i, a v = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact absurd h1 (level_pos hst).ne'
      · exact h1
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => ha v)).mp hs
    rw [hpa]
    exact Finset.sum_eq_zero fun v hv => by rw [hall v hv, zero_smul]

theorem exists_heightForm_eq_level_mul_of_mem_marking {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hmark : IsCompatibleBoxSelection D.X D.s D.M) {i : Fin n}
    {μ : RatVec (r i)} (hμ : μ ∈ D.M i) : ∃ k : ℕ, 1 ≤ k ∧ D.X.l i μ = D.s.c * k := by
  obtain ⟨⟨-, k, hk⟩, hσ, hne⟩ := hmark.mem i μ hμ
  have hc : μ ∈ finiteCone (D.s.A i) := by rw [hst.gen i]; exact hσ
  have hp := heightForm_pos hst hc hne
  rw [hk] at hp
  have hk0 : (0 : ℚ) < k := pos_of_mul_pos_right hp (level_pos hst).le
  have hk0' : 0 < k := by exact_mod_cast hk0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0'.le
  refine ⟨m, by omega, ?_⟩
  rw [hk]
  push_cast
  ring

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement
