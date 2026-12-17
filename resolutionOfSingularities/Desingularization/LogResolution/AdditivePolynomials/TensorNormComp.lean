import Desingularization.LogResolution.AdditivePolynomials.OrthonormalFrameMap
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
include hi hΦ honto hsph hontoQ

lemma tensorNorm_comp_map_le (hA : HasAnalyticFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ}
    (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) (h : Fin r → S.M) :
    tensorNorm S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ m)) (f l)) (fun l => castModel hM (h l)) ≤
      tensorNorm S' hj f (fun l => castModel hM (h l)) := by
  obtain ⟨r', A, B, hF⟩ := exists_isPointwiseOrthonormalFrame hA h
  have hF' := isPointwiseOrthonormalFrame_map hi hM hΦ honto hsph hF
  set D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (δ m) with hD
  have hDA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D := isPolydiscAutomorphism_map i hi hδ.1
  set h' : Fin r → S'.M := fun l => castModel hM (h l) with hh'
  set A' : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := fun a l => map i (A a l) with hA'
  set B' : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := fun l a => map i (B l a) with hB'
  have hA'b : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A' a l) := fun a l => hasBoundedCoeffs_map i hi (hF.bA a l)
  set γ : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => ∑ l, f l * B' l a with hγ
  have hγb : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (γ a) := fun a =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hf l) (hasBoundedCoeffs_map i hi (hF.bB l a))
  set T : Fin r' → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a b => ∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b with hT
  have hTb : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T a b) := fun a b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  set G : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun b => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * map i (T a b) with hG
  have hGb : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G b) := fun b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b))
  set R : Fin r → Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun k0 l => (if k0 = l then 1 else 0) - ∑ a, B k0 a * A a l with hR
  have hRb : ∀ k0 l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (R k0 l) := fun k0 l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (by split_ifs; exacts [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hF.bB k0 a) (hF.bA a l))
  have hRz : ∀ k0, liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l))) h' = 0 := by
    intro k0
    have e1 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l))) = fun l => map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (R k0 l)) :=
      funext fun l => comp_map i hi hδ.1 (hRb k0 l)
    rw [e1, hh', liftCombination_map hM hΦ]
    have e2 := liftCombination_comp_congr hδ (f := R k0) (g := fun _ => 0) (hRb k0) (fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero)
      (h := h) (by rw [liftCombination_single_sub_sum_mul_eq_zero hF.id k0]; unfold liftCombination; simp [baseToAll_zero])
    rw [e2]; unfold liftCombination; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, baseToAll_zero]
  have hsplit : ∀ l, f l - tupleOfFrameCoords γ A' l = ∑ k0, f k0 * map i (R k0 l) := by
    intro l
    simp only [tupleOfFrameCoords, hγ, hR, map_sub, map_sum, map_mul, apply_ite (map i), map_one, map_zero, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_mul, Finset.mul_sum, hA', hB', mul_assoc]
    rw [Finset.sum_comm]
  have step1 : liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f l)) h' = liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) h' := by
    rw [← sub_eq_zero, ← liftCombination_sub]
    have e : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f l) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) = fun l => ∑ k0, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f k0) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l)) := by
      funext l
      rw [← comp_sub_of_hasBoundedCoeffs hDA (hf l) (hasBoundedCoeffs_tupleOfFrameCoords hγb hA'b l), hsplit l,
        comp_sum_of_hasBoundedCoeffs hDA _ _ fun k0 => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hf k0) (hasBoundedCoeffs_map i hi (hRb k0 l))]
      exact Finset.sum_congr rfl fun k0 _ => comp_mul_of_hasBoundedCoeffs hDA (hf k0) (hasBoundedCoeffs_map i hi (hRb k0 l))
    rw [e]
    have e2 := liftCombination_sum_mul (S := S') (hj := hj) (fun k0 => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f k0)) (fun k0 l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l))) h'
    rw [e2]
    exact Finset.sum_eq_zero fun k0 _ => by rw [hRz k0, mul_zero]
  have step2 : liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) h' = liftCombination S' hj (tupleOfFrameCoords G A') h' := by
    have e1 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) = fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l) := by
      funext l
      rw [show tupleOfFrameCoords γ A' l = ∑ a, γ a * A' a l from rfl,
        comp_sum_of_hasBoundedCoeffs hDA _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hγb a) (hA'b a l)]
      exact Finset.sum_congr rfl fun a _ => comp_mul_of_hasBoundedCoeffs hDA (hγb a) (hA'b a l)
    have e3 : ∀ a, liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) h' = liftCombination S' hj (tupleOfFrameCoords (fun b => map i (T a b)) A') h' := by
      intro a
      have e4 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) = fun l => map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) :=
        funext fun l => comp_map i hi hδ.1 (hF.bA a l)
      have e5 : tupleOfFrameCoords (fun b => map i (T a b)) A' = fun l => map i (tupleOfFrameCoords (T a) A l) := by
        funext l; simp only [tupleOfFrameCoords, map_sum, map_mul, hA']
      rw [e4, e5, hh', liftCombination_map hM hΦ, liftCombination_map hM hΦ, ← liftCombination_eq_tupleOfFrameCoords hF]
    rw [e1]
    have e6 := liftCombination_sum_mul (S := S') (hj := hj) (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) (fun a l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) h'
    rw [e6]
    calc ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) * liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) h'
        = ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) * liftCombination S' hj (tupleOfFrameCoords (fun b => map i (T a b)) A') h' :=
          Finset.sum_congr rfl fun a _ => by rw [e3 a]
      _ = liftCombination S' hj (fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * tupleOfFrameCoords (fun b => map i (T a b)) A' l) h' := (liftCombination_sum_mul _ _ h').symm
      _ = liftCombination S' hj (tupleOfFrameCoords G A') h' := by rw [sum_mul_tupleOfFrameCoords]
  have hwf : tensorNorm S' hj f h' = tensorNorm S' hj (tupleOfFrameCoords γ A') h' := by rw [tensorNorm_eq_supNorm_liftCombination, tensorNorm_eq_supNorm_liftCombination, ← liftCombination_eq_tupleOfFrameCoords hF' f]
  rw [tensorNorm_eq_supNorm_liftCombination, step1, step2, ← tensorNorm_eq_supNorm_liftCombination]
  refine tensorNorm_tupleOfFrameCoords_le hontoQ hF' hGb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun b => ?_
  refine supNorm_sum_le _ (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b)))
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun a => ?_
  calc Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * map i (T a b)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) * Desingularization.NonarchimedeanAnalysis.supNorm (map i (T a b)) :=
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b))
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (γ a) * 1 := by
        rw [supNorm_map i hi]
        exact mul_le_mul (supNorm_comp_le hDA (hγb a)) (supNorm_sum_comp_mul_le_one honto hF hδ a b) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (γ a) := mul_one _
    _ ≤ tensorNorm S' hj f h' := by rw [hwf]; exact supNorm_le_tensorNorm_tupleOfFrameCoords hontoQ hF' hγb a

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
