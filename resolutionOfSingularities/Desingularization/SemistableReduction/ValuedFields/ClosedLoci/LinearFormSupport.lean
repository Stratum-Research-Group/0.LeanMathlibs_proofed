import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SupNormOfMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]

lemma support_linearForm_subset {n : ℕ} {g h : series j K} (hg : support n g) (hh : support n h) : support n (g - h) :=
  fun J hJ => by rw [map_sub, hg J hJ, hh J hJ, sub_zero]

lemma support_linearForm_of_degree_one {g : series j K} (h0 : constantCoeff g = 0) : support 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h0]

lemma norm_mul_sub_lt {N k l : ℕ} {A A' B B' : series j K}
    (hA : support k A) (hA' : support k A') (hAd : support (N + k) (A - A'))
    (hB : support l B) (hB' : support l B') (hBd : support (N + l) (B - B')) :
    support (k + l) (A * B) ∧ support (k + l) (A' * B') ∧ support (N + (k + l)) (A * B - A' * B') := by
  refine ⟨hA.mul hB, hA'.mul hB', ?_⟩
  have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [e]
  refine support.add ?_ ?_
  · have := hAd.mul hB
    rwa [show N + k + l = N + (k + l) by omega] at this
  · have := hA'.mul hBd
    rwa [show k + (N + l) = N + (k + l) by omega] at this

lemma linearForm_monomial_single (τ : Fin j → series j K) (a : Fin j) (b : ℕ) :
    monomialSet τ (Finsupp.single a b) = τ a ^ b := by
  simp [monomialSet, Finsupp.prod_single_index]

variable {N : ℕ} {ε ε' : Fin j → series j K}

lemma norm_pow_sub_lt (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, support (N + 1) (ε m - ε' m)) (a : Fin j) (b : ℕ) :
    support b (ε a ^ b) ∧ support b (ε' a ^ b) ∧ support (N + b) (ε a ^ b - ε' a ^ b) := by
  induction b with
  | zero => exact ⟨by simpa using support_one, by simpa using support_one, fun J _ => by simp⟩
  | succ b ih =>
    simp only [pow_succ]
    exact norm_mul_sub_lt ih.1 ih.2.1 ih.2.2 (support_linearForm_of_degree_one (h0 a)) (support_linearForm_of_degree_one (h0' a)) (hd a)

lemma norm_monomialSubst_sub_lt (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, support (N + 1) (ε m - ε' m)) (I : Fin j →₀ ℕ) :
    support I.degree (monomialSet ε I) ∧ support I.degree (monomialSet ε' I) ∧
      support (N + I.degree) (monomialSet ε I - monomialSet ε' I) := by
  induction I using Finsupp.induction_linear with
  | zero =>
    simp only [monomialSum_zero, map_zero, sub_self]
    exact ⟨support_one, support_one, fun J _ => by simp⟩
  | add f g hf hg =>
    rw [monomialSum_add, monomialSum_add, map_add]
    exact norm_mul_sub_lt hf.1 hf.2.1 hf.2.2 hg.1 hg.2.1 hg.2.2
  | single a b =>
    rw [linearForm_monomial_single, linearForm_monomial_single, Finsupp.degree_single]
    exact norm_pow_sub_lt h0 h0' hd a b

lemma coeff_comp_finite (h0 : ∀ m, constantCoeff (ε m) = 0) (H : series j K) (J : Fin j →₀ ℕ) :
    coeff J (comparison ε H) = ∑ I ∈ (finite_setOf_degree_le (σ := Fin j) J.degree).toFinset,
      coeff I H * coeff J (monomialSet ε I) := by
  rw [coeff_comp]
  apply tsum_eq_sum
  intro I hI
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
  rw [support_monomial h0 I J hI, mul_zero]

lemma degree_linearForm_eq_one {I : Fin j →₀ ℕ} (h : I.degree = 1) : ∃ b, I = Finsupp.single b 1 := by
  have hI : I ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨b, hb⟩ := Finsupp.ne_iff.1 hI
  have hb1 : I b ≤ 1 := h ▸ Finsupp.le_degree b I
  have hb' : I b = 1 := by
    simp at hb
    omega
  refine ⟨b, ?_⟩
  have hle : Finsupp.single b 1 ≤ I := by
    intro c
    by_cases hc : c = b
    · subst hc
      simp [hb']
    · simp [Finsupp.single_apply, Ne.symm hc]
  obtain ⟨r, rfl⟩ := le_iff_exists_add.1 hle
  have : r.degree = 0 := by
    rw [map_add, Finsupp.degree_single] at h
    omega
  rw [Finsupp.degree_eq_zero_iff] at this
  rw [this, add_zero]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
