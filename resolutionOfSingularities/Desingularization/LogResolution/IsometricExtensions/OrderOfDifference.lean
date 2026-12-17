import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]

lemma hasOrderAtLeast_sub {n : ℕ} {g h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (hg : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n g) (hh : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n h) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (g - h) :=
  fun J hJ => by rw [map_sub, hg J hJ, hh J hJ, sub_zero]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (h0 : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h0]

lemma hasOrderAtLeast_mul_sub_mul {N k l : ℕ} {A A' B B' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K}
    (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k A) (hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k A') (hAd : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + k) (A - A'))
    (hB : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast l B) (hB' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast l B') (hBd : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + l) (B - B')) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (k + l) (A * B) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (k + l) (A' * B') ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + (k + l)) (A * B - A' * B') := by
  refine ⟨hA.mul hB, hA'.mul hB', ?_⟩
  have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [e]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add ?_ ?_
  · have := hAd.mul hB
    rwa [show N + k + l = N + (k + l) by omega] at this
  · have := hA'.mul hBd
    rwa [show k + (N + l) = N + (k + l) by omega] at this

lemma monomialSubst_single (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (a : Fin j) (b : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single a b) = τ a ^ b := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

variable {N : ℕ} {ε ε' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K}

lemma hasOrderAtLeast_pow_sub_pow (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) (a : Fin j) (b : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast b (ε a ^ b) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast b (ε' a ^ b) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + b) (ε a ^ b - ε' a ^ b) := by
  induction b with
  | zero => exact ⟨by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, fun J _ => by simp⟩
  | succ b ih =>
    simp only [pow_succ]
    exact hasOrderAtLeast_mul_sub_mul ih.1 ih.2.1 ih.2.2 (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0 a)) (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0' a)) (hd a)

lemma hasOrderAtLeast_monomialSubst_sub (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast I.degree (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast I.degree (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε' I) ∧
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + I.degree) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε' I) := by
  induction I using Finsupp.induction_linear with
  | zero =>
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, map_zero, sub_self]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, fun J _ => by simp⟩
  | add f g hf hg =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, map_add]
    exact hasOrderAtLeast_mul_sub_mul hf.1 hf.2.1 hf.2.2 hg.1 hg.2.1 hg.2.2
  | single a b =>
    rw [monomialSubst_single, monomialSubst_single, Finsupp.degree_single]
    exact hasOrderAtLeast_pow_sub_pow h0 h0' hd a b

lemma coeff_comp_eq_sum_degree_le (h0 : ∀ m, constantCoeff (ε m) = 0) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (J : Fin j →₀ ℕ) :
    coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε H) = ∑ I ∈ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).toFinset,
      coeff I H * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  apply tsum_eq_sum
  intro I hI
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I J hI, mul_zero]

lemma exists_eq_single_of_degree_eq_one {I : Fin j →₀ ℕ} (h : I.degree = 1) : ∃ b, I = Finsupp.single b 1 := by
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
end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
