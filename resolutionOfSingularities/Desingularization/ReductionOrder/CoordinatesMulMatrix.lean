import Desingularization.ReductionOrder.QuotientBasisCoordinates
import Desingularization.ReductionOrder.PowApproxByPullback
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → PolydiscSeries j P} {bas : Fin d → PolydiscSeries j P} (hQ : IsQuotientBasis w bas)
include hQ

lemma hasSubst : HasSubst w := hasSubst_of_constantCoeff_eq_zero fun m => (hQ.hw m).2

omit hQ in
lemma subst_one : subst w (1 : PolydiscSeries j P) = 1 := by
  rw [show (1 : PolydiscSeries j P) = C 1 from (map_one C).symm, MvPowerSeries.subst_C, map_one]

omit hQ in
lemma subst_zero : subst w (0 : PolydiscSeries j P) = 0 := by
  rw [show (0 : PolydiscSeries j P) = C 0 from (map_zero C).symm, MvPowerSeries.subst_C, map_zero]

lemma isCoordinates_unique {f : PolydiscSeries j P} {c c' : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) (hc' : IsCoordinates w bas f c') :
    c = c' := by
  have hs := hasSubst hQ
  funext i
  have hb : ∀ i, HasBoundedCoeffs (c i - c' i) := fun i => hasBoundedCoeffs_sub (hc.1 i) (hc'.1 i)
  have h0 : ∑ i', subst w (c i' - c' i') * bas i' = 0 := by
    simp only [subst_sub hs, sub_mul, Finset.sum_sub_distrib]
    rw [← hc.2, ← hc'.2, sub_self]
  have := hQ.hiso _ hb i
  rw [h0, supNorm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hb i) (le_antisymm this (supNorm_nonneg _)))

lemma coordinates_eq_of_isCoordinates {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) {c : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) : coordinates w bas f = c :=
  isCoordinates_unique hQ (isCoordinates_coordinates hQ hf) hc

lemma hasBoundedCoeffs_coordinates {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (i : Fin d) : HasBoundedCoeffs (coordinates w bas f i) := (isCoordinates_coordinates hQ hf).1 i

lemma supNorm_coordinates_le {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (i : Fin d) : supNorm (coordinates w bas f i) ≤ supNorm f := by
  have h := isCoordinates_coordinates hQ hf
  have := hQ.hiso _ h.1 i
  rwa [← h.2] at this

omit hQ in
lemma hasBoundedCoeffs_basis_of_isQuotientBasis (hQ : IsQuotientBasis w bas) (t : Fin d) : HasBoundedCoeffs (bas t) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)

lemma isCoordinates_basis_single (t : Fin d) : IsCoordinates w bas (bas t) (Pi.single t 1) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = t
    · subst h; rw [Pi.single_eq_same]; exact hasBoundedCoeffs_one
    · rw [Pi.single_eq_of_ne h]; exact hasBoundedCoeffs_zero
  · rw [Finset.sum_eq_single t]
    · rw [Pi.single_eq_same, subst_one, one_mul]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, subst_zero, zero_mul]
    · simp

lemma isCoordinates_add {f g : PolydiscSeries j P} {c c' : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) (hc' : IsCoordinates w bas g c') :
    IsCoordinates w bas (f + g) (c + c') := by
  have hs := hasSubst hQ
  refine ⟨fun i => hasBoundedCoeffs_add (hc.1 i) (hc'.1 i), ?_⟩
  rw [hc.2, hc'.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, subst_add hs, add_mul]

lemma isCoordinates_subst_mul {f : PolydiscSeries j P} {c : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) :
    IsCoordinates w bas (subst w g * f) (fun i => g * c i) := by
  have hs := hasSubst hQ
  refine ⟨fun i => hasBoundedCoeffs_mul hg (hc.1 i), ?_⟩
  rw [hc.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPowerSeries.subst_mul hs]; ring

lemma isCoordinates_sum {ι : Type*} (s : Finset ι) {f : ι → PolydiscSeries j P} {c : ι → Fin d → PolydiscSeries j P}
    (h : ∀ a ∈ s, IsCoordinates w bas (f a) (c a)) : IsCoordinates w bas (∑ a ∈ s, f a) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ?_, ?_⟩
    · simpa using hasBoundedCoeffs_zero
    · simp [subst_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isCoordinates_add hQ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma isCoordinates_mul_basis_mulMatrix {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (t : Fin d) :
    IsCoordinates w bas (f * bas t) (fun s => mulMatrix w bas f s t) :=
  isCoordinates_coordinates hQ (hasBoundedCoeffs_mul hf (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t))

lemma mulMatrix_mul {f h : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hh : HasBoundedCoeffs h) : mulMatrix w bas (f * h) = mulMatrix w bas f * mulMatrix w bas h := by
  refine Matrix.ext fun s t => ?_
  have hs := hasSubst hQ
  have key : IsCoordinates w bas (f * h * bas t) (fun s => (mulMatrix w bas f * mulMatrix w bas h) s t) := by
    have e : f * h * bas t = ∑ u, subst w (mulMatrix w bas h u t) * (f * bas u) := by
      rw [mul_assoc, (isCoordinates_mul_basis_mulMatrix hQ hh t).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_; ring
    rw [e]
    have := isCoordinates_sum hQ Finset.univ (fun u _ => isCoordinates_subst_mul hQ (isCoordinates_mul_basis_mulMatrix hQ hf u) (hasBoundedCoeffs_coordinates hQ (hasBoundedCoeffs_mul hh (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) u))
    have e2 : (fun s => (mulMatrix w bas f * mulMatrix w bas h) s t) =
        ∑ u, (fun i => coordinates w bas (h * bas t) u * mulMatrix w bas f i u) := by
      funext s
      rw [Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      show mulMatrix w bas f s u * mulMatrix w bas h u t = mulMatrix w bas h u t * mulMatrix w bas f s u
      ring
    rw [e2]; exact this
  show coordinates w bas (f * h * bas t) s = _
  rw [coordinates_eq_of_isCoordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_mul hf hh) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) key]

lemma mulMatrix_subst {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) : mulMatrix w bas (subst w g) = g • (1 : Matrix (Fin d) (Fin d) (PolydiscSeries j P)) := by
  classical
  refine Matrix.ext fun s t => ?_
  have key := isCoordinates_subst_mul hQ (isCoordinates_basis_single hQ t) hg
  show coordinates w bas (subst w g * bas t) s = _
  rw [coordinates_eq_of_isCoordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_subst hQ.hw hg) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) key]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : s = t
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, if_neg h]

lemma mulMatrix_sub {f h : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hh : HasBoundedCoeffs h) : mulMatrix w bas (f - h) = mulMatrix w bas f - mulMatrix w bas h := by
  refine Matrix.ext fun s t => ?_
  have hs := hasSubst hQ
  have key : IsCoordinates w bas ((f - h) * bas t) (fun s => mulMatrix w bas f s t - mulMatrix w bas h s t) := by
    have e : (f - h) * bas t = f * bas t + (-1 : P) • (h * bas t) := by
      rw [neg_one_smul, sub_mul, sub_eq_add_neg]
    have h2 := isCoordinates_subst_mul hQ (isCoordinates_mul_basis_mulMatrix hQ hh t) (hasBoundedCoeffs_C (-1 : P))
    rw [MvPowerSeries.subst_C] at h2
    have := isCoordinates_add hQ (isCoordinates_mul_basis_mulMatrix hQ hf t) h2
    rw [show (f - h) * bas t = f * bas t + C (-1) * (h * bas t) by
      rw [map_neg, map_one]; ring]
    convert this using 1
    funext s; simp only [Pi.add_apply, map_neg, map_one]; ring
  show coordinates w bas ((f - h) * bas t) s = _
  rw [coordinates_eq_of_isCoordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub hf hh) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) key]
  rfl

lemma relNorm_mul {f h : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hh : HasBoundedCoeffs h) : relNorm w bas (f * h) = relNorm w bas f * relNorm w bas h := by
  unfold relNorm; rw [mulMatrix_mul hQ hf hh, Matrix.det_mul]

lemma relNorm_pow {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (n : ℕ) : relNorm w bas (f ^ n) = relNorm w bas f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← subst_one (w := w)]
    unfold relNorm; rw [mulMatrix_subst hQ hasBoundedCoeffs_one, one_smul, Matrix.det_one, subst_one]
  | succ n ih => rw [pow_succ, relNorm_mul hQ (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma relNorm_subst {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) : relNorm w bas (subst w g) = g ^ d := by
  unfold relNorm; rw [mulMatrix_subst hQ hg, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

end

end Desingularization.NilpotentDerivations.OrderIdeals
