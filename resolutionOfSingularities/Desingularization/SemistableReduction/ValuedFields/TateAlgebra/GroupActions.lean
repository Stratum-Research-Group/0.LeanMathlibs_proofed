import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.FlagSpaces
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  (ex : L →+* MvPowerSeries (Fin m) Q)

def grading (g : Q ≃+* Q) : Prop :=
  (∀ a : Q, a ≠ 0 → ‖g a - a‖ < ‖a‖) ∧ ∀ (r : ℕ) (c : Fin r → Q) (h : Fin r → L),
    supNorm (∑ s, g (c s) • ex (h s)) = supNorm (∑ s, c s • ex (h s))

def IsInvariant (f : MvPowerSeries (Fin m) Q) : Prop :=
  ∃ (r : ℕ) (c : Fin r → Q) (h : Fin r → L), f = ∑ s, c s • ex (h s)

noncomputable def groupAction (g : Q ≃+* Q) (f : MvPowerSeries (Fin m) Q) : MvPowerSeries (Fin m) Q := by
  classical
  exact if hf : ∃ p : (Σ r : ℕ, (Fin r → Q) × (Fin r → L)), f = ∑ s, p.2.1 s • ex (p.2.2 s) then
    ∑ s, g (hf.choose.2.1 s) • ex (hf.choose.2.2 s) else f

variable {ex} (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
include hr

lemma isRestricted_linearCombination {r : ℕ} (c : Fin r → Q) (h : Fin r → L) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ s, c s • ex (h s)) :=
  isRestricted_sum _ _ fun s _ => isRestricted_smul _ (hr _)

lemma isBounded_linearCombination {r : ℕ} (c : Fin r → Q) (h : Fin r → L) : IsBounded (∑ s, c s • ex (h s)) :=
  isBounded_of_isRestricted (isRestricted_linearCombination hr c h)

lemma IsInvariant.restrict {f : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := by
  obtain ⟨r, c, h, rfl⟩ := hf; exact isRestricted_linearCombination hr c h

lemma action_eq {g : Q ≃+* Q} (hg : grading ex g) {f : MvPowerSeries (Fin m) Q} {r : ℕ} {c : Fin r → Q}
    {h : Fin r → L} (hf : f = ∑ s, c s • ex (h s)) : groupAction ex g f = ∑ s, g (c s) • ex (h s) := by
  classical
  have hex : ∃ p : (Σ r : ℕ, (Fin r → Q) × (Fin r → L)), f = ∑ s, p.2.1 s • ex (p.2.2 s) :=
    ⟨⟨r, c, h⟩, hf⟩
  rw [groupAction, dif_pos hex]
  set p := hex.choose
  have hp : f = ∑ s, p.2.1 s • ex (p.2.2 s) := hex.choose_spec
  set c'' : Fin (p.1 + r) → Q := Fin.append p.2.1 (-c)
  set h'' : Fin (p.1 + r) → L := Fin.append p.2.2 h
  have h0 : ∑ s, c'' s • ex (h'' s) = 0 := by
    rw [Fin.sum_univ_add]; simp only [c'', h'', Fin.append_left, Fin.append_right, Pi.neg_apply,
      neg_smul, Finset.sum_neg_distrib]
    rw [← hp, ← hf]; simp
  have h1 := hg.2 _ c'' h''
  rw [h0, supNorm_zero] at h1
  have h2 := eq_zero_of_supNorm_eq_zero (isBounded_linearCombination hr _ _) h1
  rw [Fin.sum_univ_add] at h2
  simp only [c'', h'', Fin.append_left, Fin.append_right, Pi.neg_apply, map_neg, neg_smul,
    Finset.sum_neg_distrib] at h2
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h2)

lemma exists_action {g : Q ≃+* Q} (hg : grading ex g) (h : L) : groupAction ex g (ex h) = ex h := by
  have := action_eq hr hg (f := ex h) (r := 1) (c := fun _ => 1) (h := fun _ => h) (by simp)
  simpa using this

lemma IsInvariant.add {f f' : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hf' : IsInvariant ex f') : IsInvariant ex (f + f') := by
  obtain ⟨r, c, h, rfl⟩ := hf; obtain ⟨r', c', h', rfl⟩ := hf'
  refine ⟨r + r', Fin.append c c', Fin.append h h', ?_⟩
  rw [Fin.sum_univ_add]; simp

lemma IsInvariant.smul (a : Q) {f : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) : IsInvariant ex (a • f) := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact ⟨r, fun s => a * c s, h, by rw [Finset.smul_sum]; simp [smul_smul]⟩

lemma exists_mem_integers (h : L) : IsInvariant ex (ex h) := ⟨1, fun _ => 1, fun _ => h, by simp⟩

lemma mul_linearCombination {r r' : ℕ} (c : Fin r → Q) (h : Fin r → L) (c' : Fin r' → Q) (h' : Fin r' → L) :
    (∑ s, c s • ex (h s)) * (∑ t, c' t • ex (h' t)) =
      ∑ k : Fin (r * r'), (c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2) •
        ex (h (finProdFinEquiv.symm k).1 * h' (finProdFinEquiv.symm k).2) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => (c p.1 * c' p.2) • ex (h p.1 * h' p.2)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [_root_.map_mul, smul_mul_smul_comm]

lemma IsInvariant.mul {f f' : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hf' : IsInvariant ex f') : IsInvariant ex (f * f') := by
  obtain ⟨r, c, h, rfl⟩ := hf; obtain ⟨r', c', h', rfl⟩ := hf'
  exact ⟨_, _, _, mul_linearCombination hr c h c' h'⟩

variable {g : Q ≃+* Q} (hg : grading ex g)
include hg

lemma action_add {f f' : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hf' : IsInvariant ex f') :
    groupAction ex g (f + f') = groupAction ex g f + groupAction ex g f' := by
  obtain ⟨r, c, h, rfl⟩ := hf; obtain ⟨r', c', h', rfl⟩ := hf'
  rw [action_eq hr hg rfl, action_eq hr hg rfl,
    action_eq hr hg (c := Fin.append c c') (h := Fin.append h h') (by rw [Fin.sum_univ_add]; simp)]
  rw [Fin.sum_univ_add]; simp

lemma action_smul (a : Q) {f : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) :
    groupAction ex g (a • f) = g a • groupAction ex g f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  rw [action_eq hr hg rfl, action_eq hr hg (c := fun s => a * c s) (h := h)
    (by rw [Finset.smul_sum]; simp [smul_smul])]
  rw [Finset.smul_sum]; simp [smul_smul]

lemma action_sub {f f' : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hf' : IsInvariant ex f') :
    groupAction ex g (f - f') = groupAction ex g f - groupAction ex g f' := by
  have h1 := action_add hr hg hf (hf'.smul hr (-1))
  rw [action_smul hr hg _ hf'] at h1
  simpa [sub_eq_add_neg] using h1

lemma action_mul {f f' : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hf' : IsInvariant ex f') :
    groupAction ex g (f * f') = groupAction ex g f * groupAction ex g f' := by
  obtain ⟨r, c, h, rfl⟩ := hf; obtain ⟨r', c', h', rfl⟩ := hf'
  rw [action_eq hr hg rfl, action_eq hr hg rfl, action_eq hr hg (mul_linearCombination hr c h c' h'), mul_linearCombination hr]
  simp [_root_.map_mul]

lemma supNorm_action {f : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) : supNorm (groupAction ex g f) = supNorm f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  rw [action_eq hr hg rfl]; exact hg.2 r c h

lemma IsInvariant.action {f : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) : IsInvariant ex (groupAction ex g f) := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact ⟨r, fun s => g (c s), h, action_eq hr hg rfl⟩

lemma action_one : groupAction ex g 1 = 1 := by
  have := exists_action hr hg 1; rwa [map_one] at this

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q}

lemma norm_map {g : Q ≃+* Q} (hg : grading ex g) (a : Q) : ‖g a‖ = ‖a‖ := by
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

lemma grading.symm {g : Q ≃+* Q} (hg : grading ex g) : grading ex g.symm := by
  refine ⟨fun a ha => ?_, fun r c h => ?_⟩
  · have h1 : g.symm a - a = g.symm (a - g a) := by simp [_root_.map_sub]
    rw [h1]
    have hgs : ∀ b, ‖g.symm b‖ = ‖b‖ := fun b => by
      have := norm_map hg (g.symm b); rw [RingEquiv.apply_symm_apply] at this; exact this.symm
    rw [hgs, norm_sub_rev]; exact hg.1 a ha
  · have := hg.2 r (fun s => g.symm (c s)) h
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.symm

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
