import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.HeightForm

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

variable {n : ℕ} {r : Fin n → ℕ}

def refinedPointSet (D : SubdivisionStepData n r) (i : Fin n) : Set (RatVec (r i)) :=
  {p | p ∈ D.X.cellCone i ∧ D.X.l i p = D.e * D.s.c ∧ IsIntegerRat (D.markedCoeff i p) ∧ ∀ a, IsIntegerRat (D.residualCoeff i p a)}

theorem coeffs_le_multiplier_of_heightForm_eq (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hsimp : D.s.IsSimplicial)
    (hmark : IsCompatibleBoxSelection D.X D.s D.M) {i : Fin n} {p : RatVec (r i)} (hp : p ∈ finiteCone (D.s.A i))
    (hl : D.X.l i p = D.e * D.s.c) :
    (∀ a ∈ D.s.A i, D.residualCoeff i p a ≤ D.e) ∧ (D.markedPoint i (D.support i p) ≠ 0 → D.markedCoeff i p ≤ D.e) := by
  have hdec := eq_markedCoeff_smul_add_sum hExistsUniqueCoordinates hst hsimp hp
  have hsA : D.support i p ⊆ D.s.A i := Finset.filter_subset _ _
  have hμc : D.markedPoint i (D.support i p) ∈ finiteCone (D.s.A i) := finiteCone_mono hsA (markedPoint_mem_finiteCone D i _)
  have hlμ := heightForm_nonneg hst hμc
  have hc := level_pos hst
  have hx0 := markedCoeff_nonneg D i p
  have hsum : D.X.l i (∑ a ∈ D.s.A i, D.residualCoeff i p a • a) = D.s.c * ∑ a ∈ D.s.A i, D.residualCoeff i p a := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [map_smul, smul_eq_mul, (hst.mem i v hv).2.2, mul_comm]
  have hl2 : (D.e : ℚ) * D.s.c = D.markedCoeff i p * D.X.l i (D.markedPoint i (D.support i p)) +
      D.s.c * ∑ a ∈ D.s.A i, D.residualCoeff i p a := by
    rw [← hl, ← hsum, ← smul_eq_mul, ← map_smul, ← map_add, ← hdec]
  have hxl : 0 ≤ D.markedCoeff i p * D.X.l i (D.markedPoint i (D.support i p)) := mul_nonneg hx0 hlμ
  have hS : ∑ a ∈ D.s.A i, D.residualCoeff i p a ≤ D.e := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨fun a ha => le_trans (Finset.single_le_sum (fun b _ => residualCoeff_nonneg D i p b) ha) hS, fun h0 => ?_⟩
  obtain ⟨k, hk1, hk⟩ := exists_heightForm_eq_level_mul_of_mem_marking hst hmark (markedPoint_mem_marking_and_halfOpenBox D i _ h0).1
  rw [hk] at hl2
  have hk1' : (1 : ℚ) ≤ k := by exact_mod_cast hk1
  have hy0 : 0 ≤ ∑ a ∈ D.s.A i, D.residualCoeff i p a := Finset.sum_nonneg fun b _ => residualCoeff_nonneg D i p b
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_left hk1' (mul_nonneg hx0 hc.le)]

theorem exists_fin_eq_of_isIntegerRat (e : ℕ) (q : ℚ) (hq : IsIntegerRat q) (h0 : 0 ≤ q) (he : q ≤ e) : ∃ m : Fin (e + 1), (m : ℚ) = q := by
  obtain ⟨k, rfl⟩ := hq
  have hk0 : 0 ≤ k := by exact_mod_cast h0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hme : m ≤ e := by exact_mod_cast he
  exact ⟨⟨m, by omega⟩, by simp⟩

theorem refinedPointSet_finite (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hsimp : D.s.IsSimplicial)
    (hmark : IsCompatibleBoxSelection D.X D.s D.M) (i : Fin n) : (refinedPointSet D i).Finite := by
  let f : {ω // ω ∈ (D.s.A i).powerset} × Fin (D.e + 1) × (D.s.A i → Fin (D.e + 1)) → RatVec (r i) :=
    fun t => ((t.2.1 : ℕ) : ℚ) • D.markedPoint i t.1.1 + ∑ a : D.s.A i, ((t.2.2 a : ℕ) : ℚ) • (a : RatVec (r i))
  refine (Set.finite_range f).subset ?_
  rintro p ⟨hσ, hl, hx, hy⟩
  have hp : p ∈ finiteCone (D.s.A i) := by rw [hst.gen i]; exact hσ
  obtain ⟨hyb, hxb⟩ := coeffs_le_multiplier_of_heightForm_eq hExistsUniqueCoordinates hst hsimp hmark hp hl
  have hdec := eq_markedCoeff_smul_add_sum hExistsUniqueCoordinates hst hsimp hp
  have hyf : ∀ a : D.s.A i, ∃ m : Fin (D.e + 1), (m : ℚ) = D.residualCoeff i p a := fun a =>
    exists_fin_eq_of_isIntegerRat _ _ (hy a) (residualCoeff_nonneg D i p a) (hyb a a.2)
  choose ym hym using hyf
  have hω : D.support i p ∈ (D.s.A i).powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have hsum : ∑ a : D.s.A i, ((ym a : ℕ) : ℚ) • (a : RatVec (r i)) = ∑ a ∈ D.s.A i, D.residualCoeff i p a • a := by
    rw [← Finset.sum_coe_sort (D.s.A i)]
    exact Finset.sum_congr rfl fun a _ => by rw [hym a]
  by_cases h0 : D.markedPoint i (D.support i p) = 0
  · refine ⟨(⟨D.support i p, hω⟩, 0, ym), ?_⟩
    rw [h0, smul_zero, zero_add] at hdec
    simp only [f, Fin.val_zero, Nat.cast_zero, zero_smul, zero_add]
    rw [hsum]
    exact hdec.symm
  · obtain ⟨xm, hxm⟩ := exists_fin_eq_of_isIntegerRat _ _ hx (markedCoeff_nonneg D i p) (hxb h0)
    refine ⟨(⟨D.support i p, hω⟩, xm, ym), ?_⟩
    simp only [f]
    rw [hsum, hxm]
    exact hdec.symm

theorem isIntegral_add {k : ℕ} {p q : RatVec k} (hp : IsIntegral p) (hq : IsIntegral q) : IsIntegral (p + q) := fun t => by
  obtain ⟨a, ha⟩ := hp t
  obtain ⟨b, hb⟩ := hq t
  exact ⟨a + b, by simp [ha, hb]⟩

theorem isIntegral_smul {k : ℕ} {p : RatVec k} {c : ℚ} (hc : IsIntegerRat c) (hp : IsIntegral p) : IsIntegral (c • p) := fun t => by
  obtain ⟨a, ha⟩ := hp t
  obtain ⟨b, rfl⟩ := hc
  exact ⟨b * a, by simp [ha]⟩

theorem isIntegral_sum {k : ℕ} {ι : Type*} (S : Finset ι) (f : ι → RatVec k) (h : ∀ x ∈ S, IsIntegral (f x)) :
    IsIntegral (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => exact fun t => ⟨0, by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegral_add (h a (Finset.mem_insert_self a S))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem isIntegral_of_mem_refinedPointSet (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hsimp : D.s.IsSimplicial)
    (hmark : IsCompatibleBoxSelection D.X D.s D.M) {i : Fin n} {p : RatVec (r i)} (hp : p ∈ refinedPointSet D i) : IsIntegral p := by
  obtain ⟨hσ, -, hx, hy⟩ := hp
  have hp' : p ∈ finiteCone (D.s.A i) := by rw [hst.gen i]; exact hσ
  rw [eq_markedCoeff_smul_add_sum hExistsUniqueCoordinates hst hsimp hp']
  refine isIntegral_add ?_ (isIntegral_sum _ _ fun a ha => isIntegral_smul (hy a) (hst.mem i a ha).1)
  by_cases h0 : D.markedPoint i (D.support i p) = 0
  · rw [h0, smul_zero]
    exact fun t => ⟨0, by simp⟩
  · exact isIntegral_smul hx (hmark.mem i _ (markedPoint_mem_marking_and_halfOpenBox D i _ h0).1).1.1

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement
