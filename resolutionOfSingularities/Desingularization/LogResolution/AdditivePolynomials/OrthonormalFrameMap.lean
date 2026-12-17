import Desingularization.LogResolution.AdditivePolynomials.FiberSumNormBound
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

include hi hΦ honto hsph in
theorem isPointwiseOrthonormalFrame_map {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) :
    IsPointwiseOrthonormalFrame S' hj (fun l => castModel hM (h l)) (fun a l => map i (A a l)) (fun l a => map i (B l a)) := by
  refine ⟨fun a l => hasBoundedCoeffs_map i hi (hF.bA a l), fun l a => hasBoundedCoeffs_map i hi (hF.bB l a), fun l => ?_,
    fun x hx c ρ hρ => ?_⟩
  · rw [hΦ (h l) _ rfl, hF.id l, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, baseToAll_map, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_mul, baseToAll_map, hΦ (h l') _ rfl]
  · rw [blockNorm_eq_supNorm_sum_smul_fiberAt hx (fun a l => hasBoundedCoeffs_map i hi (hF.bA a l))]
    have e : ∀ a, liftCombination S' hj (fun l => map i (A a l)) (fun l => castModel hM (h l)) = map i (liftCombination S hj (A a) h) :=
      fun a => liftCombination_map hM hΦ (A a) h
    simp only [e]
    exact ⟨fun hle a => (norm_le_supNorm_sum_smul_fiberAt hi honto hsph hF hx c a).trans hle, supNorm_sum_smul_fiberAt_le hi honto hsph hF hx c hρ⟩

omit [CompleteSpace Q] [IsUltrametricDist Q] [Algebra k Q] in
include honto in
lemma supNorm_sum_comp_mul_le_one {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hδ : IsDeckTransformation S hj δ) (a b : Fin r') : Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b) ≤ 1 := by
  set T : Fin r' → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a b => ∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b with hTdef
  have hT : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T a b) := fun a b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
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

omit [CompleteSpace Q] [IsUltrametricDist Q] [Algebra k Q] in
lemma liftCombination_single_sub_sum_mul_eq_zero {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hid : ∀ l, S.Φ (h l) = ∑ a, baseToAll hj (B l a) * ∑ l', baseToAll hj (A a l') * S.Φ (h l'))
    (k0 : Fin r) :
    liftCombination S hj (fun l => (if k0 = l then 1 else 0) - ∑ a, B k0 a * A a l) h = 0 := by
  rw [liftCombination_sub, sub_eq_zero]
  have e1 : liftCombination S hj (fun l => if k0 = l then (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else 0) h = S.Φ (h k0) := by
    unfold liftCombination; simp [apply_ite (baseToAll hj), baseToAll_one, baseToAll_zero]
  have e2 := liftCombination_sum_mul (S := S) (hj := hj) (fun a => B k0 a) (fun a l => A a l) h
  rw [e1, e2, hid k0]; rfl

lemma supNorm_sum_le {σ : Type} {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ Q} (hF : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F a))
    {C' : ℝ} (hC : 0 ≤ C') (h : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (F a) ≤ C') : Desingularization.NonarchimedeanAnalysis.supNorm (∑ a ∈ s, F a) ≤ C' := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC; intro I; rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hF a) I).trans (h a)

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
