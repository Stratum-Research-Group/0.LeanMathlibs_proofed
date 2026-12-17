import Desingularization.OrthogonalPBasis.PthPowerExpansion

open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

def zeroIndex : Fin n → Fin p := fun _ => ⟨0, hp.out.pos⟩

def singleIndex (m : Fin n) : Fin n → Fin p := fun m' => if m' = m then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

lemma basisMonomial_zeroIndex : basisMonomial z (zeroIndex (p := p)) = 1 := by simp [basisMonomial, zeroIndex]

lemma shiftedMonomialSeries_zeroIndex : shiftedMonomialSeries z (zeroIndex (p := p)) = 1 := by simp [shiftedMonomialSeries, zeroIndex]

lemma basisMonomial_singleIndex (m : Fin n) : basisMonomial z (singleIndex (p := p) m) = z m := by
  unfold basisMonomial singleIndex
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma shiftedMonomialSeries_singleIndex (m : Fin n) : shiftedMonomialSeries z (singleIndex (p := p) m) = C (z m) + X m := by
  unfold shiftedMonomialSeries singleIndex
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma truncatedTaylorMap_one (hu : IsOrthonormalPBasis p z) (N : ℕ) : truncatedTaylorMap hu N 1 = 1 := by
  induction N with
  | zero => simp [truncatedTaylorMap_zero_eq_C]
  | succ N ih =>
    have h1 : (1 : E) = basisMonomial z (zeroIndex (p := p)) * 1 ^ p := by rw [basisMonomial_zeroIndex]; simp
    conv_lhs => rw [h1]
    rw [truncatedTaylorMap_succ_basisMonomial_mul_pow, ih, shiftedMonomialSeries_zeroIndex]; simp

lemma coeffEqBelowPow_truncatedTaylorMap_basis (hu : IsOrthonormalPBasis p z) (N : ℕ) (m : Fin n) : CoeffEqBelowPow p N (truncatedTaylorMap hu N (z m)) (C (z m) + X m) := by
  cases N with
  | zero =>
    rw [coeffEqBelowPow_zero_iff, constantCoeff_truncatedTaylorMap]; simp
  | succ N =>
    have h1 : z m = basisMonomial z (singleIndex (p := p) m) * 1 ^ p := by rw [basisMonomial_singleIndex]; simp
    conv_lhs => rw [h1]
    rw [truncatedTaylorMap_succ_basisMonomial_mul_pow, truncatedTaylorMap_one, shiftedMonomialSeries_singleIndex]; simp only [one_pow, mul_one]
    exact CoeffEqBelowPow.refl _ _

lemma coeffEqBelowPow_truncatedTaylorMap_succ (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : CoeffEqBelowPow p N (truncatedTaylorMap hu (N + 1) x) (truncatedTaylorMap hu N x) := by
  induction N generalizing x with
  | zero => rw [coeffEqBelowPow_zero_iff, constantCoeff_truncatedTaylorMap, constantCoeff_truncatedTaylorMap]
  | succ N ih =>
    rw [truncatedTaylorMap_succ hu (N + 1), truncatedTaylorMap_succ hu N]
    exact CoeffEqBelowPow.sum _ fun I _ => (CoeffEqBelowPow.refl _ _).mul (ih _).frobenius

lemma coeffEqBelowPow_truncatedTaylorMap_of_le (hu : IsOrthonormalPBasis p z) {M N : ℕ} (h : M ≤ N) (x : E) :
    CoeffEqBelowPow p M (truncatedTaylorMap hu N x) (truncatedTaylorMap hu M x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact CoeffEqBelowPow.refl _ _
  | succ k ih =>
    exact ((coeffEqBelowPow_truncatedTaylorMap_succ hu (M + k) x).mono hp.out.pos (by omega)).trans (ih (by omega))

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

lemma coeffEqBelowPow_truncatedTaylorMap_mul (hu : IsOrthonormalPBasis p z) (N : ℕ) :
    ∀ x y : E, CoeffEqBelowPow p N (truncatedTaylorMap hu N (x * y)) (truncatedTaylorMap hu N x * truncatedTaylorMap hu N y) := by
  induction N with
  | zero =>
    intro x y
    rw [coeffEqBelowPow_zero_iff, map_mul, constantCoeff_truncatedTaylorMap, constantCoeff_truncatedTaylorMap, constantCoeff_truncatedTaylorMap]
  | succ N ih =>
    have hprod : ∀ {ι : Type} (s : Finset ι) (w : ι → E),
        CoeffEqBelowPow p N (truncatedTaylorMap hu N (∏ m ∈ s, w m)) (∏ m ∈ s, truncatedTaylorMap hu N (w m)) := by
      intro ι s w
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.prod_empty, truncatedTaylorMap_one]; exact CoeffEqBelowPow.refl _ _
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (ih _ _).trans ((CoeffEqBelowPow.refl _ _).mul ihs)
    have hpow : ∀ (w : E) (k : ℕ), CoeffEqBelowPow p N (truncatedTaylorMap hu N (w ^ k)) (truncatedTaylorMap hu N w ^ k) := by
      intro w k
      simpa using hprod (Finset.range k) (fun _ => w)
    have hW : ∀ Q : Fin n → ℕ, CoeffEqBelowPow p N (truncatedTaylorMap hu N (∏ m, z m ^ Q m))
        (∏ m, (C (z m) + X m) ^ Q m) := fun Q =>
      (hprod Finset.univ _).trans (CoeffEqBelowPow.prod _ fun m _ => (hpow _ _).trans ((coeffEqBelowPow_truncatedTaylorMap_basis hu N m).pow _))
    intro x y
    have ex_xy : x * y = ∑ I, ∑ J, basisMonomial z (addMod I J) *
        ((∏ m, z m ^ (((I m : ℕ) + J m) / p)) * (pthPowerExpansion hu x I * pthPowerExpansion hu y J)) ^ p := by
      conv_lhs => rw [eq_sum_pthPowerExpansion hu x, eq_sum_pthPowerExpansion hu y]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      have h := prod_pow_mul_prod_pow z I J
      rw [show basisMonomial z I * pthPowerExpansion hu x I ^ p * (basisMonomial z J * pthPowerExpansion hu y J ^ p) =
        (basisMonomial z I * basisMonomial z J) * (pthPowerExpansion hu x I * pthPowerExpansion hu y J) ^ p by ring]
      unfold basisMonomial
      rw [h, mul_pow, mul_pow]
      simp only [addMod]
      ring
    rw [ex_xy]
    simp only [truncatedTaylorMap_sum, truncatedTaylorMap_succ_basisMonomial_mul_pow]
    rw [truncatedTaylorMap_succ hu N x, truncatedTaylorMap_succ hu N y, Finset.sum_mul_sum]
    refine CoeffEqBelowPow.sum _ fun I _ => CoeffEqBelowPow.sum _ fun J _ => ?_
    have hS : shiftedMonomialSeries z I * shiftedMonomialSeries z J = shiftedMonomialSeries z (addMod I J) *
        (∏ m, (C (z m) + X m) ^ (((I m : ℕ) + J m) / p)) ^ p := by
      unfold shiftedMonomialSeries; rw [prod_pow_mul_prod_pow]; rfl
    rw [show shiftedMonomialSeries z I * truncatedTaylorMap hu N (pthPowerExpansion hu x I) ^ p * (shiftedMonomialSeries z J * truncatedTaylorMap hu N (pthPowerExpansion hu y J) ^ p) =
      (shiftedMonomialSeries z I * shiftedMonomialSeries z J) * (truncatedTaylorMap hu N (pthPowerExpansion hu x I) * truncatedTaylorMap hu N (pthPowerExpansion hu y J)) ^ p by ring,
      hS, mul_assoc, ← mul_pow]
    exact (CoeffEqBelowPow.refl _ _).mul (CoeffEqBelowPow.frobenius ((ih _ _).trans ((hW _).mul (ih _ _))))

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}
  [IsUltrametricDist E]

def IsCoeffBounded (c : ℝ) (f : MvPowerSeries (Fin n) E) : Prop := ∀ I, ‖coeff I f‖ ≤ c

lemma IsCoeffBounded.mul {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {f g : MvPowerSeries (Fin n) E} (hf : IsCoeffBounded c f)
    (hg : IsCoeffBounded d g) : IsCoeffBounded (c * d) (f * g) := fun I => by
  classical
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun x _ => by
    rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hc

lemma IsCoeffBounded.sum {c : ℝ} (hc : 0 ≤ c) {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (h : ∀ i ∈ s, IsCoeffBounded c (f i)) : IsCoeffBounded c (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i hi => h i hi I

lemma isCoeffBounded_one : IsCoeffBounded 1 (1 : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma IsCoeffBounded.pow {c : ℝ} (hc : 0 ≤ c) {f : MvPowerSeries (Fin n) E} (hf : IsCoeffBounded c f) (k : ℕ) :
    IsCoeffBounded (c ^ k) (f ^ k) := by
  induction k with
  | zero => simpa using isCoeffBounded_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul (pow_nonneg hc k) hc hf

lemma isCoeffBounded_C_add_X {m : Fin n} (hz : ‖z m‖ ≤ 1) : IsCoeffBounded 1 (C (z m) + X m : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [map_add, coeff_C, coeff_X]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hz]

lemma isCoeffBounded_shiftedMonomialSeries (hz : ∀ m, ‖z m‖ ≤ 1) (I : Fin n → Fin p) : IsCoeffBounded 1 (shiftedMonomialSeries z I) := by
  unfold shiftedMonomialSeries
  classical
  have : ∀ s : Finset (Fin n), IsCoeffBounded 1 (∏ m ∈ s, (C (z m) + X m) ^ (I m : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isCoeffBounded_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      simpa using ((isCoeffBounded_C_add_X (hz a)).pow zero_le_one (I a : ℕ)).mul (by simp) zero_le_one ih
  exact this _

lemma norm_basis_le_one (hu : IsOrthonormalPBasis p z) (m : Fin n) : ‖z m‖ ≤ 1 := (hu.2 (fun _ => 0) zeroIndex).2 m

lemma isCoeffBounded_truncatedTaylorMap (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : IsCoeffBounded ‖x‖ (truncatedTaylorMap hu N x) := by
  induction N generalizing x with
  | zero =>
    intro I; classical
    rw [truncatedTaylorMap_zero_eq_C, coeff_C]; split_ifs <;> simp
  | succ N ih =>
    rw [truncatedTaylorMap_succ]
    refine IsCoeffBounded.sum (norm_nonneg _) _ fun I _ => ?_
    have h := (isCoeffBounded_shiftedMonomialSeries (norm_basis_le_one hu) I).mul zero_le_one (by positivity)
      ((ih (pthPowerExpansion hu x I)).pow (norm_nonneg _) p)
    exact fun J => (h J).trans (by rw [one_mul]; exact norm_pthPowerExpansion_pow_le hu x I)

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
