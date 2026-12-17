import Desingularization.BoundedPowerSeries.IsometryMap
import Desingularization.LogResolution.AdditivePolynomials.BaseSupportedSeries
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma fiberCoeff_baseToAll_mul (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (baseToAll hj f * G) I = f * fiberCoeff hj G I := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_mul, coeff_mul]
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
    have hx : coeff x (baseToAll hj f) ≠ 0 := left_ne_zero_of_mul hne
    rw [coeff_baseToAll] at hx
    have hR : SupportInBase j x := by
      by_contra h; rw [if_neg h] at hx; exact hx rfl
    have hx0 : ∀ m : Fin n, j ≤ (m : ℕ) → x m = 0 := fun m hm => by
      by_contra h
      have := hR m (Finsupp.mem_support_iff.2 h)
      omega
    have hy : Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj y) + Finsupp.mapDomain Subtype.val I = y := by
      ext m
      have e := DFunLike.congr_fun hxy m
      rw [Finsupp.add_apply, Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_subtypeVal_apply] at e
      rw [Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_subtypeVal_apply]
      by_cases hm : (m : ℕ) < j
      · rw [dif_pos hm, dif_neg (by omega), add_zero, restrictBase_apply]; rfl
      · rw [dif_neg hm, dif_pos (by omega), zero_add]
        rw [dif_neg hm, dif_pos (by omega), zero_add, hx0 m (by omega), zero_add] at e
        exact e.symm
    have hJ : restrictBase hj x + restrictBase hj y = J := by
      ext m
      have e := DFunLike.congr_fun hxy (Fin.castLE hj m)
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj), mapDomain_subtypeVal_apply,
        dif_neg (by simp)] at e
      rw [Finsupp.add_apply, restrictBase_apply, restrictBase_apply, e, add_zero]
    refine ⟨(restrictBase hj x, restrictBase hj y), ?_, ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]; exact hJ
    · simp only
      rw [coeff_fiberCoeff, hy]
      rw [coeff_baseToAll, if_pos hR] at hne
      exact hne
    · simp only [Prod.mk.injEq]
      exact ⟨mapDomain_castLE_restrictBase hj hR, hy⟩
  · rintro ⟨d, e⟩ _ _
    simp only
    rw [coeff_mapDomain_baseToAll, coeff_fiberCoeff]

lemma fiberCoeff_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (∑ i ∈ s, F i) I = ∑ i ∈ s, fiberCoeff hj (F i) I := by
  ext J; simp only [coeff_fiberCoeff, map_sum]

lemma hasBoundedCoeffs_fiberCoeff (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj F I) := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨C, fun _ => hC _⟩

lemma supNorm_fiberCoeff_le (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj F I) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF _

variable [IsUltrametricDist P] [CompleteSpace P]

lemma evalTsum_sum {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) : Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

end

section

theorem tensorNorm_eq_iSup_blockNorm {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
    (S : TangentModelData p ι t j) (hj : j ≤ n) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h : Fin r → S.M) (hΦ : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ (h s))) :
    tensorNorm S hj c h = ⨆ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  set F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := ∑ s, baseToAll hj (c s) * S.Φ (h s) with hFdef
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_baseToAll hj (hc s)) (hΦ s)
  have hw : tensorNorm S hj c h = Desingularization.NonarchimedeanAnalysis.supNorm F := rfl
  have hfib : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ I,
      ‖coeff I (∑ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (c s) • restrictToFiberAt hj a (S.Φ (h s)))‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj F I)‖ := by
    intro a ha I
    congr 1
    rw [map_sum, hFdef, fiberCoeff_sum, evalTsum_sum ha _ _
      (fun s => hasBoundedCoeffs_fiberCoeff hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_baseToAll hj (hc s)) (hΦ s)) I)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fiberCoeff_baseToAll_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hc s) (hasBoundedCoeffs_fiberCoeff hj (hΦ s) I), coeff_smul]
    rfl
  have hbdd : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ I, ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj F I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := fun a ha I =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hasBoundedCoeffs_fiberCoeff hj hF I)).trans (supNorm_fiberCoeff_le hj hF I)
  have hfb : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (c s) • restrictToFiberAt hj a (S.Φ (h s))) :=
    fun a ha => ⟨Desingularization.NonarchimedeanAnalysis.supNorm F, fun I => by rw [hfib a ha I]; exact hbdd a ha I⟩
  have hblk : ∀ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
    intro a
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by rw [hfib a.1 a.2 I]; exact hbdd a.1 a.2 I
  have hB : BddAbove (Set.range fun a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} =>
      blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm F, by rintro _ ⟨a, rfl⟩; exact hblk a⟩
  have hne : Nonempty {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} := ⟨⟨0, fun m => by simp⟩⟩
  rw [hw]
  apply le_antisymm
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Real.iSup_nonneg fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => ?_
    have e : ‖coeff K F‖ = ‖coeff (restrictBase hj K) (fiberCoeff hj F (restrictFiber (j := j) K))‖ := by
      rw [coeff_fiberCoeff, mapDomain_restrictBase_add_mapDomain_restrictFiber hj K]
    rw [e]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberCoeff hj hF _) _).trans ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_eq_iSup_norm_evalTsum_of_isLargeValuedField hP (hasBoundedCoeffs_fiberCoeff hj hF _)]
    refine ciSup_le fun a => le_ciSup_of_le hB a ?_
    rw [← hfib a.1 a.2]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hfb a.1 a.2) _
  · exact ciSup_le hblk

end

end Desingularization.LogResolution.AnalyticFrames.BallSubgroup
