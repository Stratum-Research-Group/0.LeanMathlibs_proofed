import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismMap
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeriesLift
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma coeffValuation_restrict_lift_mul (hj : j ≤ n) (f : series j P) (G : series n P) (I : valuationVector n j →₀ ℕ) :
    coordinateValuation hj (chartLift hj f * G) I = f * coordinateValuation hj G I := by
  classical
  ext J
  rw [coeff_rescale, coeff_mul, coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => (Finsupp.mapDomain (Fin.castLE hj) x.1,
    Finsupp.mapDomain (Fin.castLE hj) x.2 + Finsupp.mapDomain Subtype.val I)) ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ hde _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hde ⊢
    simp only
    rw [← add_assoc, ← Finsupp.mapDomain_add, hde]
  · rintro ⟨d, e⟩ _ _ ⟨d', e'⟩ _ _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Finsupp.mapDomain_injective (castLE_injective hj) heq.1
    have h2 := Finsupp.mapDomain_injective (castLE_injective hj) (add_right_cancel heq.2)
    rw [h1, h2]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    simp only at hxy hne
    have hx : coeff x (chartLift hj f) ≠ 0 := left_ne_zero_of_mul hne
    rw [coeff_lift] at hx
    have hR : MemSubring j x := by
      by_contra h; rw [if_neg h] at hx; exact hx rfl
    have hx0 : ∀ m : Fin n, j ≤ (m : ℕ) → x m = 0 := fun m hm => by
      by_contra h
      have := hR m (Finsupp.mem_support_iff.2 h)
      omega
    have hy : Finsupp.mapDomain (Fin.castLE hj) (restrict hj y) + Finsupp.mapDomain Subtype.val I = y := by
      ext m
      have e := DFunLike.congr_fun hxy m
      rw [Finsupp.add_apply, Finsupp.add_apply, mapBounded_apply, mapValuation_apply] at e
      rw [Finsupp.add_apply, mapBounded_apply, mapValuation_apply]
      by_cases hm : (m : ℕ) < j
      · rw [dif_pos hm, dif_neg (by omega), add_zero, restrict_apply]; rfl
      · rw [dif_neg hm, dif_pos (by omega), zero_add]
        rw [dif_neg hm, dif_pos (by omega), zero_add, hx0 m (by omega), zero_add] at e
        exact e.symm
    have hJ : restrict hj x + restrict hj y = J := by
      ext m
      have e := DFunLike.congr_fun hxy (Fin.castLE hj m)
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj), mapValuation_apply,
        dif_neg (by simp)] at e
      rw [Finsupp.add_apply, restrict_apply, restrict_apply, e, add_zero]
    refine ⟨(restrict hj x, restrict hj y), ?_, ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]; exact hJ
    · simp only
      rw [coeff_rescale, hy]
      rw [coeff_lift, if_pos hR] at hne
      exact hne
    · simp only [Prod.mk.injEq]
      exact ⟨map_restrict hj hR, hy⟩
  · rintro ⟨d, e⟩ _ _
    simp only
    rw [coeff_lift_map, coeff_rescale]

lemma coeffValuation_restrict_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (F : ι → series n P) (I : valuationVector n j →₀ ℕ) :
    coordinateValuation hj (∑ i ∈ s, F i) I = ∑ i ∈ s, coordinateValuation hj (F i) I := by
  ext J; simp only [coeff_rescale, map_sum]

lemma isBounded_coeffValuation_restrict (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) : IsBounded (coordinateValuation hj F I) := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨C, fun _ => hC _⟩

lemma supNorm_coeffValuation_restrict_le (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj F I) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F :=
  supNorm_le (supNorm_nonneg _) fun _ => norm_coeff_le_supNorm hF _

variable [IsUltrametricDist P] [CompleteSpace P]

lemma evalAt_restrict_sum {a : Fin j → P} (ha : IsInDomain a) {ι : Type*} (s : Finset ι) (f : ι → series j P)
    (hf : ∀ i, IsBounded (f i)) : evalAt a (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      eval_add ha (hf i) (hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

end

section

theorem weightNorm_eq_iSup {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
    (S : ChartPredatum p ι t j) (hj : j ≤ n) (hP : LargeAction k P) {r : ℕ} (c : Fin r → series j P)
    (hc : ∀ s, IsBounded (c s)) (h : Fin r → S.M) (hΦ : ∀ s, IsBounded (S.Φ (h s))) :
    chartWeight S hj c h = ⨆ a : {a : Fin j → P // IsInDomain a}, blockBound S hj a.1 (fun s => evalAt a.1 (c s)) h := by
  have := completeSpace_of_sphericallyComplete hP.sph
  set F : series n P := ∑ s, chartLift hj (c s) * S.Φ (h s) with hFdef
  have hF : IsBounded F := hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_lift hj (hc s)) (hΦ s)
  have hw : chartWeight S hj c h = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := rfl
  have hfib : ∀ a : Fin j → P, IsInDomain a → ∀ I,
      ‖coeff I (∑ s, evalAt a (c s) • fiberAt hj a (S.Φ (h s)))‖ = ‖evalAt a (coordinateValuation hj F I)‖ := by
    intro a ha I
    congr 1
    rw [map_sum, hFdef, coeffValuation_restrict_sum, evalAt_restrict_sum ha _ _
      (fun s => isBounded_coeffValuation_restrict hj (hasBoundedCoeffs_mul (hasBoundedCoeffs_lift hj (hc s)) (hΦ s)) I)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeffValuation_restrict_lift_mul, eval_mul ha (hc s) (isBounded_coeffValuation_restrict hj (hΦ s) I), coeff_smul]
    rfl
  have hbdd : ∀ a : Fin j → P, IsInDomain a → ∀ I, ‖evalAt a (coordinateValuation hj F I)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := fun a ha I =>
    (norm_eval_le (fun m => (ha m).le) _ (isBounded_coeffValuation_restrict hj hF I)).trans (supNorm_coeffValuation_restrict_le hj hF I)
  have hfb : ∀ a : Fin j → P, IsInDomain a → IsBounded (∑ s, evalAt a (c s) • fiberAt hj a (S.Φ (h s))) :=
    fun a ha => ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F, fun I => by rw [hfib a ha I]; exact hbdd a ha I⟩
  have hblk : ∀ a : {a : Fin j → P // IsInDomain a}, blockBound S hj a.1 (fun s => evalAt a.1 (c s)) h ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
    intro a
    exact supNorm_le (supNorm_nonneg _) fun I => by rw [hfib a.1 a.2 I]; exact hbdd a.1 a.2 I
  have hB : BddAbove (Set.range fun a : {a : Fin j → P // IsInDomain a} =>
      blockBound S hj a.1 (fun s => evalAt a.1 (c s)) h) := ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F, by rintro _ ⟨a, rfl⟩; exact hblk a⟩
  have hne : Nonempty {a : Fin j → P // IsInDomain a} := ⟨⟨0, fun m => by simp⟩⟩
  rw [hw]
  apply le_antisymm
  · refine supNorm_le (Real.iSup_nonneg fun a => supNorm_nonneg _) fun K => ?_
    have e : ‖coeff K F‖ = ‖coeff (restrict hj K) (coordinateValuation hj F (restrictValuation (j := j) K))‖ := by
      rw [coeff_rescale, decompose_eq hj K]
    rw [e]
    refine (norm_coeff_le_supNorm (isBounded_coeffValuation_restrict hj hF _) _).trans ?_
    rw [supNorm_eq_iSup_of_large hP (isBounded_coeffValuation_restrict hj hF _)]
    refine ciSup_le fun a => le_ciSup_of_le hB a ?_
    rw [← hfib a.1 a.2]
    exact norm_coeff_le_supNorm (hfb a.1 a.2) _
  · exact ciSup_le hblk

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
