import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowCombination
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

open Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] {v : Valuation K ℝ≥0}

abbrev ValuationResidueField (v : Valuation K ℝ≥0) := IsLocalRing.ResidueField v.valuationSubring

open Classical in
noncomputable def residue (v : Valuation K ℝ≥0) (x : K) : ValuationResidueField v :=
  if h : v x ≤ 1 then IsLocalRing.residue _ ⟨x, h⟩ else 0

lemma residue_eq_isLocalRing_residue (x : K) (h : v x ≤ 1) : residue v x = IsLocalRing.residue _ ⟨x, h⟩ := dif_pos h

lemma residue_eq_zero_iff {x : K} (h : v x ≤ 1) : residue v x = 0 ↔ v x < 1 := by
  rw [residue_eq_isLocalRing_residue x h, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one.symm

lemma residue_add {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : residue v (x + y) = residue v x + residue v y := by
  rw [residue_eq_isLocalRing_residue x hx, residue_eq_isLocalRing_residue y hy, residue_eq_isLocalRing_residue _ ((v.map_add x y).trans (max_le hx hy)), ← map_add]; rfl

lemma residue_sub {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : residue v (x - y) = residue v x - residue v y := by
  rw [residue_eq_isLocalRing_residue x hx, residue_eq_isLocalRing_residue y hy, residue_eq_isLocalRing_residue _ ((v.map_sub x y).trans (max_le hx hy)), ← map_sub]; rfl

lemma residue_mul {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : residue v (x * y) = residue v x * residue v y := by
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  rw [residue_eq_isLocalRing_residue x hx, residue_eq_isLocalRing_residue y hy, residue_eq_isLocalRing_residue _ hxy, ← map_mul]; rfl

lemma residue_one : residue v (1 : K) = 1 := by
  rw [residue_eq_isLocalRing_residue 1 (by simp), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

lemma residue_pow {x : K} (hx : v x ≤ 1) (n : ℕ) : residue v (x ^ n) = residue v x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [map_pow]; exact pow_le_one₀ zero_le hx) hx, ih, pow_succ]

lemma residue_zero : residue v (0 : K) = 0 := by
  rw [residue_eq_zero_iff (by simp)]; simp

lemma residue_sum {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, v (f i) ≤ 1) :
    residue v (∑ i ∈ s, f i) = ∑ i ∈ s, residue v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact residue_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residue_add (hf a (Finset.mem_insert_self _ _))
      (Valuation.map_sum_le v fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma residue_prod {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, v (f i) ≤ 1) :
    residue v (∏ i ∈ s, f i) = ∏ i ∈ s, residue v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residue_mul (hf a (Finset.mem_insert_self _ _)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    rw [map_prod]
    exact Finset.prod_le_one' fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma exists_residue_eq (ξ : ValuationResidueField v) : ∃ x, v x ≤ 1 ∧ residue v x = ξ := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ξ
  exact ⟨a, a.2, by rw [residue_eq_isLocalRing_residue _ a.2]⟩

lemma valuation_eq_one_of_residue_ne_zero {x : K} (h : v x ≤ 1) (h0 : residue v x ≠ 0) : v x = 1 :=
  le_antisymm h (not_lt.1 fun hl => h0 ((residue_eq_zero_iff h).2 hl))

theorem charP_valuationResidueField [CharP K p] (v : Valuation K ℝ≥0) : CharP (ValuationResidueField v) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  rw [← map_natCast (IsLocalRing.residue v.valuationSubring) p]
  have : (p : v.valuationSubring) = 0 := Subtype.ext (by simp)
  rw [this, map_zero]

lemma residue_basisMonomial {b : ℕ} {Y : Fin b → K} (hY : ∀ i, v (Y i) ≤ 1) (I : Fin b → Fin p) :
    residue v (basisMonomial Y I) = basisMonomial (fun i => residue v (Y i)) I := by
  rw [basisMonomial, residue_prod _ _ (fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (hY i))]
  exact Finset.prod_congr rfl fun i _ => residue_pow (hY i) _

lemma ne_zero_of_isOrthogonal_basisMonomial {L : Type u} [Field L] {w : Valuation L ℝ≥0} {S : Subfield L} {b : ℕ}
    {z : Fin b → L} (h : IsOrthogonal w S (fun I : Fin b → Fin p => basisMonomial z I)) (i : Fin b) : z i ≠ 0 := by
  have := h.1 (fun _ => ⟨1, hp.out.one_lt⟩)
  simp only [basisMonomial, pow_one] at this
  exact (Finset.prod_ne_zero_iff.1 this) i (Finset.mem_univ _)
