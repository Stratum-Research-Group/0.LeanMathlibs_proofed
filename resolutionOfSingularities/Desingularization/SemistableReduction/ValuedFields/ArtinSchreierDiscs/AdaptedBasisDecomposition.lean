import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.AdaptedBasis
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ChangeOfVariables
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → series j P} {bas : Fin d → series j P} (hQ : AdaptedBasis w bas)
include hQ

lemma hasSubst_weighted_of : HasSubst w := hasSubst_C fun m => (hQ.hw m).2

omit hQ in
lemma subst_one_eq : subst w (1 : series j P) = 1 := by
  rw [show (1 : series j P) = C 1 from (map_one C).symm, MvPowerSeries.subst_C, map_one]

omit hQ in
lemma subst_zero_eq : subst w (0 : series j P) = 0 := by
  rw [show (0 : series j P) = C 0 from (map_zero C).symm, MvPowerSeries.subst_C, map_zero]

lemma coeffVector_unique {f : series j P} {c c' : Fin d → series j P} (hc : decomposition w bas f c) (hc' : decomposition w bas f c') :
    c = c' := by
  have hs := hasSubst_weighted_of hQ
  funext i
  have hb : ∀ i, IsBounded (c i - c' i) := fun i => hasBoundedCoeffs_sub (hc.1 i) (hc'.1 i)
  have h0 : ∑ i', subst w (c i' - c' i') * bas i' = 0 := by
    simp only [MvPowerSeries.subst_sub hs, sub_mul, Finset.sum_sub_distrib]
    rw [← hc.2, ← hc'.2, sub_self]
  have := hQ.hiso _ hb i
  rw [h0, supNorm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hb i) (le_antisymm this (supNorm_nonneg _)))

lemma coeffVector_eq {f : series j P} (hf : IsBounded f) {c : Fin d → series j P} (hc : decomposition w bas f c) : coordinate w bas f = c :=
  coeffVector_unique hQ (coord_spec hQ hf) hc

lemma coeffVector_hasBoundedCoeffs {f : series j P} (hf : IsBounded f) (i : Fin d) : IsBounded (coordinate w bas f i) := (coord_spec hQ hf).1 i

lemma supNorm_coeffVector_le {f : series j P} (hf : IsBounded f) (i : Fin d) : supNorm (coordinate w bas f i) ≤ supNorm f := by
  have h := coord_spec hQ hf
  have := hQ.hiso _ h.1 i
  rwa [← h.2] at this

omit hQ in
lemma hasBoundedCoeffs_basis (hQ : AdaptedBasis w bas) (t : Fin d) : IsBounded (bas t) := hasBoundedCoeffs_of_isIntegral (hQ.hbas t)

lemma decomposition_basis (t : Fin d) : decomposition w bas (bas t) (Pi.single t 1) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = t
    · subst h; rw [Pi.single_eq_same]; exact hasBoundedCoeffs_one
    · rw [Pi.single_eq_of_ne h]; exact hasBoundedCoeffs_zero
  · rw [Finset.sum_eq_single t]
    · rw [Pi.single_eq_same, subst_one_eq, one_mul]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, subst_zero_eq, zero_mul]
    · simp

lemma decomposition_add {f g : series j P} {c c' : Fin d → series j P} (hc : decomposition w bas f c) (hc' : decomposition w bas g c') :
    decomposition w bas (f + g) (c + c') := by
  have hs := hasSubst_weighted_of hQ
  refine ⟨fun i => hasBoundedCoeffs_add (hc.1 i) (hc'.1 i), ?_⟩
  rw [hc.2, hc'.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, subst_add hs, add_mul]

lemma decomposition_smul {f : series j P} {c : Fin d → series j P} (hc : decomposition w bas f c) {g : series j P} (hg : IsBounded g) :
    decomposition w bas (subst w g * f) (fun i => g * c i) := by
  have hs := hasSubst_weighted_of hQ
  refine ⟨fun i => hasBoundedCoeffs_mul hg (hc.1 i), ?_⟩
  rw [hc.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPowerSeries.subst_mul hs]; ring

lemma decomposition_sum {ι : Type*} (s : Finset ι) {f : ι → series j P} {c : ι → Fin d → series j P}
    (h : ∀ a ∈ s, decomposition w bas (f a) (c a)) : decomposition w bas (∑ a ∈ s, f a) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ?_, ?_⟩
    · simpa using hasBoundedCoeffs_zero
    · simp [subst_zero_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact decomposition_add hQ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma decomposition_apply {f : series j P} (hf : IsBounded f) (t : Fin d) :
    decomposition w bas (f * bas t) (fun s => majorantFunction w bas f s t) :=
  coord_spec hQ (hasBoundedCoeffs_mul hf (hasBoundedCoeffs_basis hQ t))

lemma form_mul {f h : series j P} (hf : IsBounded f) (hh : IsBounded h) : majorantFunction w bas (f * h) = majorantFunction w bas f * majorantFunction w bas h := by
  refine Matrix.ext fun s t => ?_
  have hs := hasSubst_weighted_of hQ
  have key : decomposition w bas (f * h * bas t) (fun s => (majorantFunction w bas f * majorantFunction w bas h) s t) := by
    have e : f * h * bas t = ∑ u, subst w (majorantFunction w bas h u t) * (f * bas u) := by
      rw [mul_assoc, (decomposition_apply hQ hh t).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_; ring
    rw [e]
    have := decomposition_sum hQ Finset.univ (fun u _ => decomposition_smul hQ (decomposition_apply hQ hf u) (coeffVector_hasBoundedCoeffs hQ (hasBoundedCoeffs_mul hh (hasBoundedCoeffs_basis hQ t)) u))
    have e2 : (fun s => (majorantFunction w bas f * majorantFunction w bas h) s t) =
        ∑ u, (fun i => coordinate w bas (h * bas t) u * majorantFunction w bas f i u) := by
      funext s
      rw [Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      show majorantFunction w bas f s u * majorantFunction w bas h u t = majorantFunction w bas h u t * majorantFunction w bas f s u
      ring
    rw [e2]; exact this
  show coordinate w bas (f * h * bas t) s = _
  rw [coeffVector_eq hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_mul hf hh) (hasBoundedCoeffs_basis hQ t)) key]

lemma form_subst {g : series j P} (hg : IsBounded g) : majorantFunction w bas (subst w g) = g • (1 : Matrix (Fin d) (Fin d) (series j P)) := by
  classical
  refine Matrix.ext fun s t => ?_
  have key := decomposition_smul hQ (decomposition_basis hQ t) hg
  show coordinate w bas (subst w g * bas t) s = _
  rw [coeffVector_eq hQ (hasBoundedCoeffs_mul (isBounded_subst hQ.hw hg) (hasBoundedCoeffs_basis hQ t)) key]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : s = t
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, if_neg h]

lemma form_sub {f h : series j P} (hf : IsBounded f) (hh : IsBounded h) : majorantFunction w bas (f - h) = majorantFunction w bas f - majorantFunction w bas h := by
  refine Matrix.ext fun s t => ?_
  have hs := hasSubst_weighted_of hQ
  have key : decomposition w bas ((f - h) * bas t) (fun s => majorantFunction w bas f s t - majorantFunction w bas h s t) := by
    have h2 := decomposition_smul hQ (decomposition_apply hQ hh t) (hasBoundedCoeffs_C (-1 : P))
    rw [MvPowerSeries.subst_C] at h2
    have := decomposition_add hQ (decomposition_apply hQ hf t) h2
    rw [show (f - h) * bas t = f * bas t + C (-1) * (h * bas t) by
      rw [map_neg, map_one]; ring]
    convert this using 1
    funext s; simp only [Pi.add_apply, map_neg, map_one]; ring
  show coordinate w bas ((f - h) * bas t) s = _
  rw [coeffVector_eq hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub hf hh) (hasBoundedCoeffs_basis hQ t)) key]
  rfl

lemma norm_mul {f h : series j P} (hf : IsBounded f) (hh : IsBounded h) : norm w bas (f * h) = norm w bas f * norm w bas h := by
  unfold norm; rw [form_mul hQ hf hh, Matrix.det_mul]

lemma norm_pow {f : series j P} (hf : IsBounded f) (n : ℕ) : norm w bas (f ^ n) = norm w bas f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← subst_one_eq (w := w)]
    unfold norm; rw [form_subst hQ hasBoundedCoeffs_one, one_smul, Matrix.det_one, subst_one_eq]
  | succ n ih => rw [pow_succ, norm_mul hQ (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma norm_subst {g : series j P} (hg : IsBounded g) : norm w bas (subst w g) = g ^ d := by
  unfold norm; rw [form_subst hQ hg, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
