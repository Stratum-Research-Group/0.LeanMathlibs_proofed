import Desingularization.LogResolution.AdditivePolynomials.PointwiseOrthonormalFrame
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

lemma hasBoundedCoeffs_baseMap (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap S _) 0

lemma exists_inverse_isDeckTransformation {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) :
    ∃ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsDeckTransformation S hj σ' ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (σ' m) = X m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (δ m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
  refine ⟨σ', ⟨hσ, fun m => ?_, fun r c h hc => ?_⟩, h1, h2⟩
  · conv_lhs => rw [← hδ.2.1 m]
    rw [comp_comp_of_hasBoundedCoeffs hσ hδ.1 (hasBoundedCoeffs_baseMap m), funext h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  · have := hδ.2.2 r (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (c s)) h (fun s => hasBoundedCoeffs_comp hσ (hc s))
    rw [← this]; congr 1; funext s; rw [comp_comp_of_hasBoundedCoeffs hδ.1 hσ (hc s), funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

lemma liftCombination_comp_congr {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ} {f g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) (hg : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g l)) {h : Fin r → S.M} (hfg : liftCombination S hj f h = liftCombination S hj g h) :
    liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (f l)) h = liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (g l)) h := by
  have h0 : liftCombination S hj (fun l => f l - g l) h = 0 := by rw [liftCombination_sub, hfg, sub_self]
  have hb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l - g l) := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hf l) (hg l)
  have w := hδ.2.2 r (fun l => f l - g l) h hb
  rw [tensorNorm_eq_supNorm_liftCombination, tensorNorm_eq_supNorm_liftCombination, h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at w
  have hz := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_liftCombination (hj := hj) (fun l => hasBoundedCoeffs_comp hδ.1 (hb l)) h) w
  have e : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (f l - g l)) = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (f l) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (g l) :=
    funext fun l => comp_sub_of_hasBoundedCoeffs hδ.1 (hf l) (hg l)
  rw [e, liftCombination_sub, sub_eq_zero] at hz
  exact hz

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

lemma blockNorm_le_of_isDeckTransformation (hA : HasPointwiseOrthonormalFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockNorm S hj x c h ≤ blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m)) c h := by
  obtain ⟨r', A, B, hF⟩ := hA r h
  set y : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ.1 hx
  set γ : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a => ∑ l, C (c l) * B l a with hγdef
  have hγ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (γ a) := fun a =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hF.bB l a)
  set T : Fin r' → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a b => ∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b with hTdef
  have hT : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T a b) := fun a b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  have hTle : ∀ a b, Desingularization.NonarchimedeanAnalysis.supNorm (T a b) ≤ 1 := by
    intro a b
    have h1 := supNorm_le_tensorNorm_tupleOfFrameCoords honto hF (g := T a) (fun b => hT a b) b
    have h2 : tensorNorm S hj (tupleOfFrameCoords (T a) A) h = tensorNorm S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) h := by
      rw [tensorNorm_eq_supNorm_liftCombination, tensorNorm_eq_supNorm_liftCombination, ← liftCombination_eq_tupleOfFrameCoords hF]
    have h3 := hδ.2.2 r (A a) h (fun l => hF.bA a l)
    have h4 : tensorNorm S hj (A a) h ≤ 1 := by
      have e : A a = tupleOfFrameCoords (fun b => if b = a then 1 else 0) A := by
        funext l; simp [tupleOfFrameCoords]
      rw [e]
      refine tensorNorm_tupleOfFrameCoords_le honto hF (fun b => ?_) zero_le_one fun b => ?_
      · split_ifs
        · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
        · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
      · split_ifs
        · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
        · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_le_one
    rw [h2, h3] at h1; linarith
  set G : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun b => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a) * T a b with hGdef
  have hG : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G b) := fun b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b)
  have e1 : liftCombination S hj (fun l => C (c l)) h = liftCombination S hj (tupleOfFrameCoords γ A) h := liftCombination_eq_tupleOfFrameCoords hF _
  have key : liftCombination S hj (fun l => C (c l)) h = liftCombination S hj (tupleOfFrameCoords G A) h := by
    have e2 := liftCombination_comp_congr hδ (f := fun l => C (c l)) (g := tupleOfFrameCoords γ A) (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      (hasBoundedCoeffs_tupleOfFrameCoords hγ hF.bA) e1
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C] at e2
    rw [e2]
    have e3 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (tupleOfFrameCoords γ A l)) = fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) := by
      funext l
      rw [tupleOfFrameCoords, comp_sum_of_hasBoundedCoeffs hδ.1 _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hγ a) (hF.bA a l)]
      exact Finset.sum_congr rfl fun a _ => comp_mul_of_hasBoundedCoeffs hδ.1 (hγ a) (hF.bA a l)
    have e4 : ∀ a, liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) h = liftCombination S hj (tupleOfFrameCoords (T a) A) h := fun a =>
      liftCombination_eq_tupleOfFrameCoords hF _
    rw [e3, liftCombination_sum_mul]
    calc ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a)) * liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) h
        = ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a)) * liftCombination S hj (tupleOfFrameCoords (T a) A) h :=
          Finset.sum_congr rfl fun a _ => by rw [e4 a]
      _ = liftCombination S hj (fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a) * tupleOfFrameCoords (T a) A l) h := (liftCombination_sum_mul _ _ h).symm
      _ = liftCombination S hj (tupleOfFrameCoords G A) h := by rw [sum_mul_tupleOfFrameCoords]
  have hbx : blockNorm S hj x c h = blockNorm S hj x (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (tupleOfFrameCoords G A l)) h := by
    rw [blockNorm_evalTsum_C, blockNorm_evalTsum_eq_supNorm_fiberAt hx (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), key,
      blockNorm_evalTsum_eq_supNorm_fiberAt hx (hasBoundedCoeffs_tupleOfFrameCoords hG hF.bA)]
  have hby : blockNorm S hj y c h = blockNorm S hj y (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum y (tupleOfFrameCoords γ A l)) h := by
    rw [blockNorm_evalTsum_C, blockNorm_evalTsum_eq_supNorm_fiberAt hyD (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), e1,
      blockNorm_evalTsum_eq_supNorm_fiberAt hyD (hasBoundedCoeffs_tupleOfFrameCoords hγ hF.bA)]
  have hρ := blockNorm_nonneg (S := S) (hj := hj) y c h
  have hγy : ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (γ a)‖ ≤ blockNorm S hj y c h := by
    rw [hby]; exact (blockNorm_tupleOfFrameCoords_le_iff hF hγ hyD (blockNorm_nonneg y _ h)).1 le_rfl
  rw [hbx]
  refine (blockNorm_tupleOfFrameCoords_le_iff hF hG hx hρ).2 fun b => ?_
  rw [hGdef, evalTsum_sum hx _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b), evalTsum_comp hδ.1 hx (hγ a), norm_mul]
  have hTx : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (T a b)‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) _ (hT a b)).trans (hTle a b)
  calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (γ a)‖ * ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (T a b)‖ ≤ blockNorm S hj y c h * 1 :=
        mul_le_mul (hγy a) hTx (norm_nonneg _) hρ
    _ = _ := mul_one _

theorem sameBlock_of_isDeckTransformation (hA : HasPointwiseOrthonormalFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m) := by
  obtain ⟨σ', hσ, h1, h2⟩ := exists_inverse_isDeckTransformation hδ
  have hyD := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ.1 hx
  have hback : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m)) (σ' m)) = x := by
    funext m; rw [← evalTsum_comp hδ.1 hx (hσ.1.1 m).1.hasBoundedCoeffs, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  refine ⟨⟨hx, hyD, fun m => ?_⟩, fun r c h => le_antisymm (blockNorm_le_of_isDeckTransformation honto hA hδ hx c h) ?_⟩
  · rw [← evalTsum_comp hδ.1 hx (hasBoundedCoeffs_baseMap m), hδ.2.1 m]
  · have := blockNorm_le_of_isDeckTransformation honto hA hσ hyD c h
    rwa [hback] at this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
