import Desingularization.SemistableReduction.OrthonormalFrames.UltrametricOrthogonalBasis
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  (ex : L →+* MvPowerSeries (Fin m) Q)

def PreservesSupNormOfCombinations (g : Q ≃+* Q) : Prop :=
  (∀ a : Q, a ≠ 0 → ‖g a - a‖ < ‖a‖) ∧ ∀ (r : ℕ) (c : Fin r → Q) (h : Fin r → L),
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • ex (h s))

def IsCombinationOfImages (f : MvPowerSeries (Fin m) Q) : Prop :=
  ∃ (r : ℕ) (c : Fin r → Q) (h : Fin r → L), f = ∑ s, c s • ex (h s)

noncomputable def actOnCombination (g : Q ≃+* Q) (f : MvPowerSeries (Fin m) Q) : MvPowerSeries (Fin m) Q := by
  classical
  exact if hf : ∃ p : (Σ r : ℕ, (Fin r → Q) × (Fin r → L)), f = ∑ s, p.2.1 s • ex (p.2.2 s) then
    ∑ s, g (hf.choose.2.1 s) • ex (hf.choose.2.2 s) else f

variable {ex} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
include hr

lemma isRestricted_sum_smul {r : ℕ} (c : Fin r → Q) (h : Fin r → L) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s, c s • ex (h s)) :=
  isRestr_sum _ _ fun s _ => isRestricted_smul _ (hr _)

lemma isBounded_sum_smul {r : ℕ} (c : Fin r → Q) (h : Fin r → L) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • ex (h s)) :=
  isBdd_of_isRestr (isRestricted_sum_smul hr c h)

lemma IsCombinationOfImages.isRestricted {f : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact isRestricted_sum_smul hr c h

lemma actOnCombination_eq_sum {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g) {f : MvPowerSeries (Fin m) Q} {r : ℕ} {c : Fin r → Q}
    {h : Fin r → L} (hf : f = ∑ s, c s • ex (h s)) : actOnCombination ex g f = ∑ s, g (c s) • ex (h s) := by
  classical
  have hex : ∃ p : (Σ r : ℕ, (Fin r → Q) × (Fin r → L)), f = ∑ s, p.2.1 s • ex (p.2.2 s) :=
    ⟨⟨r, c, h⟩, hf⟩
  rw [actOnCombination, dif_pos hex]
  set p := hex.choose
  have hp : f = ∑ s, p.2.1 s • ex (p.2.2 s) := hex.choose_spec
  set c'' : Fin (p.1 + r) → Q := Fin.append p.2.1 (-c)
  set h'' : Fin (p.1 + r) → L := Fin.append p.2.2 h
  have h0 : ∑ s, c'' s • ex (h'' s) = 0 := by
    rw [Fin.sum_univ_add]; simp only [c'', h'', Fin.append_left, Fin.append_right, Pi.neg_apply,
      neg_smul, Finset.sum_neg_distrib]
    rw [← hp, ← hf]; simp
  have h1 := hg.2 _ c'' h''
  rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at h1
  have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (isBounded_sum_smul hr _ _) h1
  rw [Fin.sum_univ_add] at h2
  simp only [c'', h'', Fin.append_left, Fin.append_right, Pi.neg_apply, map_neg, neg_smul,
    Finset.sum_neg_distrib] at h2
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h2)

lemma actOnCombination_of_image {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g) (h : L) : actOnCombination ex g (ex h) = ex h := by
  have := actOnCombination_eq_sum hr hg (f := ex h) (r := 1) (c := fun _ => 1) (h := fun _ => h) (by simp)
  simpa using this

lemma IsCombinationOfImages.add {f f' : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hf' : IsCombinationOfImages ex f') : IsCombinationOfImages ex (f + f') := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  refine ⟨r + r', Fin.append c c', Fin.append h h', ?_⟩
  rw [Fin.sum_univ_add]; simp

lemma IsCombinationOfImages.smul (a : Q) {f : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) : IsCombinationOfImages ex (a • f) := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact ⟨r, fun s => a * c s, h, by rw [Finset.smul_sum]; simp [smul_smul]⟩

lemma isCombinationOfImages_image (h : L) : IsCombinationOfImages ex (ex h) := ⟨1, fun _ => 1, fun _ => h, by simp⟩

lemma sum_smul_mul_sum_smul {r r' : ℕ} (c : Fin r → Q) (h : Fin r → L) (c' : Fin r' → Q) (h' : Fin r' → L) :
    (∑ s, c s • ex (h s)) * (∑ t, c' t • ex (h' t)) =
      ∑ k : Fin (r * r'), (c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2) •
        ex (h (finProdFinEquiv.symm k).1 * h' (finProdFinEquiv.symm k).2) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => (c p.1 * c' p.2) • ex (h p.1 * h' p.2)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, smul_mul_smul_comm]

lemma IsCombinationOfImages.mul {f f' : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hf' : IsCombinationOfImages ex f') : IsCombinationOfImages ex (f * f') := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  exact ⟨_, _, _, sum_smul_mul_sum_smul hr c h c' h'⟩

variable {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g)
include hg

lemma actOnCombination_add {f f' : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hf' : IsCombinationOfImages ex f') :
    actOnCombination ex g (f + f') = actOnCombination ex g f + actOnCombination ex g f' := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  rw [actOnCombination_eq_sum hr hg rfl, actOnCombination_eq_sum hr hg rfl,
    actOnCombination_eq_sum hr hg (c := Fin.append c c') (h := Fin.append h h') (by rw [Fin.sum_univ_add]; simp)]
  rw [Fin.sum_univ_add]; simp

lemma actOnCombination_smul (a : Q) {f : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) :
    actOnCombination ex g (a • f) = g a • actOnCombination ex g f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  rw [actOnCombination_eq_sum hr hg rfl, actOnCombination_eq_sum hr hg (c := fun s => a * c s) (h := h)
    (by rw [Finset.smul_sum]; simp [smul_smul])]
  rw [Finset.smul_sum]; simp [smul_smul]

lemma actOnCombination_sub {f f' : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hf' : IsCombinationOfImages ex f') :
    actOnCombination ex g (f - f') = actOnCombination ex g f - actOnCombination ex g f' := by
  have h1 := actOnCombination_add hr hg hf (hf'.smul hr (-1))
  rw [actOnCombination_smul hr hg _ hf'] at h1
  simpa [sub_eq_add_neg] using h1

lemma actOnCombination_mul {f f' : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hf' : IsCombinationOfImages ex f') :
    actOnCombination ex g (f * f') = actOnCombination ex g f * actOnCombination ex g f' := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  rw [actOnCombination_eq_sum hr hg rfl, actOnCombination_eq_sum hr hg rfl, actOnCombination_eq_sum hr hg (sum_smul_mul_sum_smul hr c h c' h'), sum_smul_mul_sum_smul hr]
  simp [map_mul]

lemma supNorm_actOnCombination {f : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) : Desingularization.NonarchimedeanAnalysis.supNorm (actOnCombination ex g f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  rw [actOnCombination_eq_sum hr hg rfl]
  exact hg.2 r c h

lemma IsCombinationOfImages.actOnCombination {f : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) : IsCombinationOfImages ex (Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings.actOnCombination ex g f) := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact ⟨r, fun s => g (c s), h, actOnCombination_eq_sum hr hg rfl⟩

lemma actOnCombination_one : actOnCombination ex g 1 = 1 := by
  have := actOnCombination_of_image hr hg 1
  rwa [map_one] at this

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q}

lemma norm_map_of_preservesSupNormOfCombinations {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g) (a : Q) : ‖g a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · have h1 := hg.1 a ha
    have h2 : ‖g a‖ ≤ ‖a‖ := by
      have := IsUltrametricDist.norm_add_le_max (g a - a) a
      rw [sub_add_cancel] at this
      exact this.trans (max_le h1.le le_rfl)
    have h3 : ‖a‖ ≤ ‖g a‖ := by
      have := IsUltrametricDist.norm_add_le_max (a - g a) (g a)
      rw [sub_add_cancel, norm_sub_rev] at this
      rcases le_max_iff.1 this with h | h
      · exact absurd h (not_le.2 h1)
      · exact h
    exact le_antisymm h2 h3

lemma PreservesSupNormOfCombinations.symm {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g) : PreservesSupNormOfCombinations ex g.symm := by
  refine ⟨fun a ha => ?_, fun r c h => ?_⟩
  · have h1 : g.symm a - a = g.symm (a - g a) := by simp [map_sub]
    rw [h1]
    have hgs : ∀ b, ‖g.symm b‖ = ‖b‖ := fun b => by
      have := norm_map_of_preservesSupNormOfCombinations hg (g.symm b)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    rw [hgs, norm_sub_rev]
    exact hg.1 a ha
  · have := hg.2 r (fun s => g.symm (c s)) h
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.symm

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
