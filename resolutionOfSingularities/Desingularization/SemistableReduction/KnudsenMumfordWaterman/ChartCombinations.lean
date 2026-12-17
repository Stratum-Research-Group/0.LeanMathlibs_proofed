import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem zero_mem_finiteCone {r : ℕ} (S : Finset (RatVec r)) : (0 : RatVec r) ∈ finiteCone S :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem finiteCone_add_mem_of_mem {r : ℕ} {S : Finset (RatVec r)} {p q : RatVec r} (hp : p ∈ finiteCone S) (hq : q ∈ finiteCone S) :
    p + q ∈ finiteCone S := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact ⟨fun v => a v + b v, fun v => add_nonneg (ha v) (hb v), by
    simp [add_smul, Finset.sum_add_distrib]⟩

theorem nonneg_smul_mem_finiteCone {r : ℕ} {S : Finset (RatVec r)} {p : RatVec r} {t : ℚ} (ht : 0 ≤ t) (hp : p ∈ finiteCone S) :
    t • p ∈ finiteCone S := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨fun v => t * a v, fun v => mul_nonneg ht (ha v), by
    simp [Finset.smul_sum, smul_smul]⟩

theorem heightForm_nonneg_of_mem_cellCone {n : ℕ} {r : Fin n → ℕ} {X : RationalConeComplex n r} (hX : X.IsAdmissible) (i : Fin n) {p : RatVec (r i)}
    (hp : p ∈ X.cellCone i) : 0 ≤ X.l i p := by
  obtain ⟨a, ha, rfl⟩ := hp
  rw [map_sum]
  exact Finset.sum_nonneg fun v hv => by
    rw [map_smul, smul_eq_mul]; exact mul_nonneg (ha v) (hX.pos i v hv).le

theorem toNat_floor_cast_eq_of_isIntegerRat {q : ℚ} (hq : IsIntegerRat q) (h0 : 0 ≤ q) : ((⌊q⌋.toNat : ℕ) : ℚ) = q := by
  obtain ⟨m, rfl⟩ := hq
  have hm : 0 ≤ m := by exact_mod_cast h0
  rw [Int.floor_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hm]

section
variable {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} {i : Fin n} {ρ R : Finset (RatVec (r i))}

theorem markedPoint_eq_zero_of_not_marks (h : ¬ Marks D.M i ρ) : D.markedPoint i ρ = 0 := by
  show markedPointOf D.M i ρ = 0
  exact dif_neg h

theorem markedPoint_mem_marking_inter_halfOpenBox (h : Marks D.M i ρ) : D.markedPoint i ρ ∈ D.M i ∩ halfOpenBox ρ := by
  show markedPointOf D.M i ρ ∈ _
  have h' : (D.M i ∩ halfOpenBox ρ).Nonempty := h
  unfold markedPointOf
  rw [dif_pos h']
  exact h'.some_mem

theorem isChart_subset (hch : D.IsChart i ρ R) : R ⊆ ρ := by
  rcases hch.2 with ⟨-, rfl⟩ | ⟨-, b, -, -, rfl⟩
  · exact Finset.Subset.refl _
  · exact Finset.erase_subset _ _

theorem isChart_subset_points (hch : D.IsChart i ρ R) : R ⊆ D.s.A i :=
  (isChart_subset hch).trans hch.1.isTight.1

theorem markedPoint_mem_cellCone (hD : D.IsAdmissible) : D.markedPoint i ρ ∈ D.X.cellCone i := by
  by_cases h : Marks D.M i ρ
  · exact (hD.mark.mem i _ (markedPoint_mem_marking_inter_halfOpenBox h).1).2.1
  · rw [markedPoint_eq_zero_of_not_marks h]; exact zero_mem_finiteCone _

theorem exists_heightForm_markedPoint_eq_nat_mul_level (hD : D.IsAdmissible) : ∃ k : ℕ, D.X.l i (D.markedPoint i ρ) = k * D.s.c := by
  by_cases h : Marks D.M i ρ
  · obtain ⟨⟨-, m, hm⟩, hσ, -⟩ := hD.mark.mem i _ (markedPoint_mem_marking_inter_halfOpenBox h).1
    have h0 := heightForm_nonneg_of_mem_cellCone hD.good i hσ
    have hc : (1 : ℚ) ≤ D.s.c := by exact_mod_cast hD.st.cpos
    rw [hm] at h0
    have hm0 : 0 ≤ m := by
      have : (0 : ℚ) ≤ m := by nlinarith
      exact_mod_cast this
    refine ⟨m.toNat, ?_⟩
    rw [hm]
    have : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
    rw [this]; ring
  · exact ⟨0, by rw [markedPoint_eq_zero_of_not_marks h]; simp⟩

theorem exists_chartCombination_of_mem_finiteCone (p : RatVec (r i)) (hp : p ∈ finiteCone (D.chartGenerators i ρ R)) : ∃ (ξ : ℚ) (η : RatVec (r i) → ℚ), 0 ≤ ξ ∧
    (∀ a, 0 ≤ η a) ∧ (¬ Marks D.M i ρ → ξ = 0) ∧ p = ξ • D.markedPoint i ρ + ∑ a ∈ R, η a • a := by
  obtain ⟨c, hc, rfl⟩ := hp
  unfold SubdivisionStepData.chartGenerators
  by_cases hm : D.markedPoint i ρ ∈ R
  · refine ⟨0, c, le_rfl, hc, fun _ => rfl, ?_⟩
    rw [Finset.insert_eq_of_mem hm]; simp
  · rw [Finset.sum_insert hm]
    by_cases h : Marks D.M i ρ
    · exact ⟨c (D.markedPoint i ρ), c, hc _, hc, fun h' => absurd h h', rfl⟩
    · refine ⟨0, c, le_rfl, hc, fun _ => rfl, ?_⟩
      rw [markedPoint_eq_zero_of_not_marks h]; simp

theorem chartCombination_mem_finiteCone_chartGenerators {ξ : ℚ} {η : RatVec (r i) → ℚ} (hξ : 0 ≤ ξ) (hη : ∀ a, 0 ≤ η a) :
    ξ • D.markedPoint i ρ + ∑ a ∈ R, η a • a ∈ finiteCone (D.chartGenerators i ρ R) := by
  refine ⟨fun v => (if v = D.markedPoint i ρ then ξ else 0) + (if v ∈ R then η v else 0),
    fun v => add_nonneg (by split_ifs <;> simp [hξ]) (by split_ifs <;> simp [hη]), ?_⟩
  unfold SubdivisionStepData.chartGenerators
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' (insert (D.markedPoint i ρ) R), if_pos (Finset.mem_insert_self _ _), Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (Finset.subset_insert _ _)]

theorem chartCombination_mem_cellCone (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {ξ : ℚ} {η : RatVec (r i) → ℚ} (hξ : 0 ≤ ξ)
    (hη : ∀ a, 0 ≤ η a) : ξ • D.markedPoint i ρ + ∑ a ∈ R, η a • a ∈ D.X.cellCone i := by
  refine finiteCone_add_mem_of_mem (nonneg_smul_mem_finiteCone hξ (markedPoint_mem_cellCone hD)) ?_
  exact Finset.sum_induction _ (· ∈ D.X.cellCone i) (fun _ _ => finiteCone_add_mem_of_mem) (zero_mem_finiteCone _)
    (fun a ha => nonneg_smul_mem_finiteCone (hη a) ((hD.st.mem i a (isChart_subset_points hch ha)).2.1))

theorem heightForm_chartCombination (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {k : ℕ} (hk : D.X.l i (D.markedPoint i ρ) = k * D.s.c)
    (ξ : ℚ) (η : RatVec (r i) → ℚ) :
    D.X.l i (ξ • D.markedPoint i ρ + ∑ a ∈ R, η a • a) = (k * ξ + ∑ a ∈ R, η a) * D.s.c := by
  simp only [map_add, map_smul, map_sum, smul_eq_mul, hk]
  rw [Finset.sum_congr rfl (g := fun a => η a * D.s.c)
    (fun a ha => by rw [(hD.st.mem i a (isChart_subset_points hch ha)).2.2]), add_mul, Finset.sum_mul]
  ring

theorem exists_coeffs_of_mem_chartRefinedPoints (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {k : ℕ}
    (hk : D.X.l i (D.markedPoint i ρ) = k * D.s.c) {p : RatVec (r i)} (hp : p ∈ D.chartRefinedPoints i ρ R) :
    ∃ (ξ : ℕ) (η : RatVec (r i) → ℕ), (¬ Marks D.M i ρ → ξ = 0) ∧ k * ξ + ∑ a ∈ R, η a = D.e ∧
      p = (ξ : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, (η a : ℚ) • a ∧ D.markedCoeff i p = ξ ∧
      (∀ a ∈ R, D.residualCoeff i p a = η a) ∧ (∀ a, a ∉ R → D.residualCoeff i p a = 0) := by
  rw [SubdivisionStepData.chartRefinedPoints, Finset.mem_filter] at hp
  obtain ⟨hA, hG⟩ := hp
  obtain ⟨ξ0, η0, hξ0, hη0, hfr, rfl⟩ := exists_chartCombination_of_mem_finiteCone _ hG
  obtain ⟨hx, hy, hy0⟩ := hChartCoeffsOfCombination n r D hD i ρ R hch ξ0 η0 hξ0 hη0 hfr
  obtain ⟨-, hl, hxz, hyz⟩ := (hD.pts i _).1 hA
  rw [hx] at hxz
  have hηR : ∀ a ∈ R, ((⌊η0 a⌋.toNat : ℕ) : ℚ) = η0 a := fun a ha =>
    toNat_floor_cast_eq_of_isIntegerRat (by rw [← hy a ha]; exact hyz a) (hη0 a)
  have hξ : ((⌊ξ0⌋.toNat : ℕ) : ℚ) = ξ0 := toNat_floor_cast_eq_of_isIntegerRat hxz hξ0
  have hsum : ∑ a ∈ R, ((⌊η0 a⌋.toNat : ℕ) : ℚ) = ∑ a ∈ R, η0 a := Finset.sum_congr rfl hηR
  have hvec : ξ0 • D.markedPoint i ρ + ∑ a ∈ R, η0 a • a =
      ((⌊ξ0⌋.toNat : ℕ) : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, ((⌊η0 a⌋.toNat : ℕ) : ℚ) • a := by
    rw [hξ]; congr 1; exact Finset.sum_congr rfl fun a ha => by rw [hηR a ha]
  refine ⟨⌊ξ0⌋.toNat, fun a => ⌊η0 a⌋.toNat, fun h => ?_, ?_, hvec, by rw [hx, hξ],
    fun a ha => by rw [hy a ha, hηR a ha], hy0⟩
  · rw [hfr h]; simp
  · rw [heightForm_chartCombination hD hch hk] at hl
    have hc : (0 : ℚ) < D.s.c := by exact_mod_cast hD.st.cpos
    have h2 : (k : ℚ) * ξ0 + ∑ a ∈ R, η0 a = D.e := mul_right_cancel₀ hc.ne' hl
    have : ((k * ⌊ξ0⌋.toNat + ∑ a ∈ R, ⌊η0 a⌋.toNat : ℕ) : ℚ) = D.e := by
      push_cast; rw [hξ, hsum]; exact h2
    exact_mod_cast this

theorem mem_chartRefinedPoints_of_coeffs (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {k : ℕ}
    (hk : D.X.l i (D.markedPoint i ρ) = k * D.s.c) (ξ : ℕ) (η : RatVec (r i) → ℕ) (hfr : ¬ Marks D.M i ρ → ξ = 0)
    (he : k * ξ + ∑ a ∈ R, η a = D.e) :
    (ξ : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, (η a : ℚ) • a ∈ D.chartRefinedPoints i ρ R ∧
    D.markedCoeff i ((ξ : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, (η a : ℚ) • a) = ξ ∧
    (∀ a ∈ R, D.residualCoeff i ((ξ : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, (η a : ℚ) • a) a = η a) ∧
    (∀ a, a ∉ R → D.residualCoeff i ((ξ : ℚ) • D.markedPoint i ρ + ∑ a ∈ R, (η a : ℚ) • a) a = 0) := by
  have hξ : (0:ℚ) ≤ ξ := Nat.cast_nonneg _
  have hη : ∀ a, (0:ℚ) ≤ (fun a => (η a : ℚ)) a := fun a => Nat.cast_nonneg _
  obtain ⟨hx, hy, hy0⟩ := hChartCoeffsOfCombination n r D hD i ρ R hch ξ (fun a => (η a : ℚ)) hξ hη (fun h => by simp [hfr h])
  refine ⟨?_, hx, hy, hy0⟩
  rw [SubdivisionStepData.chartRefinedPoints, Finset.mem_filter]
  refine ⟨(hD.pts i _).2 ⟨chartCombination_mem_cellCone hD hch hξ hη, ?_, ?_, ?_⟩, chartCombination_mem_finiteCone_chartGenerators hξ hη⟩
  · rw [heightForm_chartCombination hD hch hk, ← he]; push_cast; ring
  · rw [hx]; exact ⟨ξ, by simp⟩
  · intro a
    by_cases ha : a ∈ R
    · rw [hy a ha]; exact ⟨η a, by simp⟩
    · rw [hy0 a ha]; exact ⟨0, by simp⟩

theorem chartCombination_coeffs_unique (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hD : D.IsAdmissible) (hch : D.IsChart i ρ R) {X X' : ℚ} {Y Y' : RatVec (r i) → ℚ}
    (hfr : ¬ Marks D.M i ρ → X = 0 ∧ X' = 0)
    (heq : X • D.markedPoint i ρ + ∑ a ∈ R, Y a • a = X' • D.markedPoint i ρ + ∑ a ∈ R, Y' a • a) :
    X = X' ∧ ∀ a ∈ R, Y a = Y' a := by
  set T := |X| + |X'| with hT
  set U : RatVec (r i) → ℚ := fun a => |Y a| + |Y' a| with hU
  have e1 : (X + T) • D.markedPoint i ρ + ∑ a ∈ R, (Y a + U a) • a =
      (X • D.markedPoint i ρ + ∑ a ∈ R, Y a • a) + (T • D.markedPoint i ρ + ∑ a ∈ R, U a • a) := by
    simp only [add_smul, Finset.sum_add_distrib]; abel
  have e2 : (X' + T) • D.markedPoint i ρ + ∑ a ∈ R, (Y' a + U a) • a =
      (X' • D.markedPoint i ρ + ∑ a ∈ R, Y' a • a) + (T • D.markedPoint i ρ + ∑ a ∈ R, U a • a) := by
    simp only [add_smul, Finset.sum_add_distrib]; abel
  have h1 : (X + T) • D.markedPoint i ρ + ∑ a ∈ R, (Y a + U a) • a =
      (X' + T) • D.markedPoint i ρ + ∑ a ∈ R, (Y' a + U a) • a := by rw [e1, e2, heq]
  have n1 : 0 ≤ X + T := by rw [hT]; linarith [neg_abs_le X, abs_nonneg X']
  have n2 : 0 ≤ X' + T := by rw [hT]; linarith [neg_abs_le X', abs_nonneg X]
  have m1 : ∀ a, 0 ≤ Y a + U a := fun a => by
    rw [hU]; dsimp only; linarith [neg_abs_le (Y a), abs_nonneg (Y' a)]
  have m2 : ∀ a, 0 ≤ Y' a + U a := fun a => by
    rw [hU]; dsimp only; linarith [neg_abs_le (Y' a), abs_nonneg (Y a)]
  have f1 : ¬ Marks D.M i ρ → X + T = 0 := fun h => by
    obtain ⟨h1, h2⟩ := hfr h; rw [hT, h1, h2]; simp
  have f2 : ¬ Marks D.M i ρ → X' + T = 0 := fun h => by
    obtain ⟨h1, h2⟩ := hfr h; rw [hT, h1, h2]; simp
  obtain ⟨hA1, hA2, -⟩ := hChartCoeffsOfCombination n r D hD i ρ R hch (X + T) (fun a => Y a + U a) n1 m1 f1
  obtain ⟨hB1, hB2, -⟩ := hChartCoeffsOfCombination n r D hD i ρ R hch (X' + T) (fun a => Y' a + U a) n2 m2 f2
  rw [h1] at hA1 hA2
  refine ⟨by linarith [hA1.symm.trans hB1], fun a ha => ?_⟩
  have := (hA2 a ha).symm.trans (hB2 a ha)
  linarith

theorem partialSum_eq_sum_filter (hch : D.IsChart i ρ R) {p : RatVec (r i)} {η : RatVec (r i) → ℚ}
    (hy : ∀ a ∈ R, D.residualCoeff i p a = η a) (hy0 : ∀ a, a ∉ R → D.residualCoeff i p a = 0) (t : ℕ) :
    D.partialSum i p t = ∑ a ∈ R.filter (fun a => D.ν i a ≤ t), η a := by
  unfold SubdivisionStepData.partialSum
  symm
  rw [Finset.sum_congr rfl (fun a ha => (hy a (Finset.mem_filter.1 ha).1).symm)]
  apply Finset.sum_subset
  · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨isChart_subset_points hch ha.1, ha.2⟩
  · intro a ha hna
    apply hy0
    intro hR
    exact hna (Finset.mem_filter.2 ⟨hR, (Finset.mem_filter.1 ha).2⟩)

end

end Desingularization.SemistableReduction.RationalConeComplexes
