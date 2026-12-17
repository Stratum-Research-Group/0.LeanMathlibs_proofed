import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdmissibleFrameBaseChange
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {S' : ChartPredatum p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
  (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk Q))]
include hi hΦ honto hsph hontoQ

lemma weightNorm_le_baseChange (hA : analyticFrame S hj) {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ}
    (f : Fin r → series j Q) (hf : ∀ l, IsBounded (f l)) (h : Fin r → S.M) :
    chartWeight S' hj (fun l => comparison (fun m => map i (δ m)) (f l)) (fun l => toModule hM (h l)) ≤
      chartWeight S' hj f (fun l => toModule hM (h l)) := by
  obtain ⟨r', A, B, hF⟩ := isAdmissibleFrame_of hA h
  have hF' := isAdmissibleFrame_baseChange hi hM hΦ honto hsph hF
  set D : Fin j → series j Q := fun m => map i (δ m) with hD
  have hDA : IsAutomorphism D := isAutomorphism_map i hi hδ.1
  set h' : Fin r → S'.M := fun l => toModule hM (h l) with hh'
  set A' : Matrix (Fin r') (Fin r) (series j Q) := fun a l => map i (A a l) with hA'
  set B' : Matrix (Fin r) (Fin r') (series j Q) := fun l a => map i (B l a) with hB'
  have hA'b : ∀ a l, IsBounded (A' a l) := fun a l => hasBoundedCoeffs_map i hi (hF.bA a l)
  set γ : Fin r' → series j Q := fun a => ∑ l, f l * B' l a with hγ
  have hγb : ∀ a, IsBounded (γ a) := fun a =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => SeriesComposition.hasBoundedCoeffs_mul (hf l) (hasBoundedCoeffs_map i hi (hF.bB l a))
  set T : Fin r' → Fin r' → series j P := fun a b => ∑ l, comparison δ (A a l) * B l b with hT
  have hTb : ∀ a b, IsBounded (T a b) := fun a b =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  set G : Fin r' → series j Q := fun b => ∑ a, comparison D (γ a) * map i (T a b) with hG
  have hGb : ∀ b, IsBounded (G b) := fun b =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b))
  set R : Fin r → Fin r → series j P := fun k0 l => (if k0 = l then 1 else 0) - ∑ a, B k0 a * A a l with hR
  have hRb : ∀ k0 l, IsBounded (R k0 l) := fun k0 l => SeriesComposition.hasBoundedCoeffs_sub (by split_ifs; exacts [SeriesComposition.hasBoundedCoeffs_one,
    SeriesComposition.hasBoundedCoeffs_zero]) (SeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => SeriesComposition.hasBoundedCoeffs_mul (hF.bB k0 a) (hF.bA a l))
  have hRz : ∀ k0, Element S' hj (fun l => comparison D (map i (R k0 l))) h' = 0 := by
    intro k0
    have e1 : (fun l => comparison D (map i (R k0 l))) = fun l => map i (comparison δ (R k0 l)) :=
      funext fun l => comp_map i hi hδ.1 (hRb k0 l)
    rw [e1, hh', elements_baseChange hM hΦ]
    have e2 := deck_congr hδ (f := R k0) (g := fun _ => 0) (hRb k0) (fun _ => SeriesComposition.hasBoundedCoeffs_zero)
      (h := h) (by rw [remainder_zero hF.id k0]; unfold Element; simp [lift_zero])
    rw [e2]; unfold Element; simp [SeriesComposition.comp_zero, lift_zero]
  have hsplit : ∀ l, f l - groupAction γ A' l = ∑ k0, f k0 * map i (R k0 l) := by
    intro l
    simp only [groupAction, hγ, hR, map_sub, map_sum, map_mul, apply_ite (map i), map_one, map_zero, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_mul, Finset.mul_sum, hA', hB', mul_assoc]
    rw [Finset.sum_comm]
  have step1 : Element S' hj (fun l => comparison D (f l)) h' = Element S' hj (fun l => comparison D (groupAction γ A' l)) h' := by
    rw [← sub_eq_zero, ← sub_mem_elements]
    have e : (fun l => comparison D (f l) - comparison D (groupAction γ A' l)) = fun l => ∑ k0, comparison D (f k0) * comparison D (map i (R k0 l)) := by
      funext l
      rw [← comp_sub hDA (hf l) (hasBoundedCoeffs_generator hγb hA'b l), hsplit l,
        comp_sum hDA _ _ fun k0 => SeriesComposition.hasBoundedCoeffs_mul (hf k0) (hasBoundedCoeffs_map i hi (hRb k0 l))]
      exact Finset.sum_congr rfl fun k0 _ => comp_mul hDA (hf k0) (hasBoundedCoeffs_map i hi (hRb k0 l))
    rw [e]
    have e2 := element_linearCombination (S := S') (hj := hj) (fun k0 => comparison D (f k0)) (fun k0 l => comparison D (map i (R k0 l))) h'
    rw [e2]
    exact Finset.sum_eq_zero fun k0 _ => by rw [hRz k0, mul_zero]
  have step2 : Element S' hj (fun l => comparison D (groupAction γ A' l)) h' = Element S' hj (groupAction G A') h' := by
    have e1 : (fun l => comparison D (groupAction γ A' l)) = fun l => ∑ a, comparison D (γ a) * comparison D (A' a l) := by
      funext l
      rw [show groupAction γ A' l = ∑ a, γ a * A' a l from rfl,
        comp_sum hDA _ _ fun a => SeriesComposition.hasBoundedCoeffs_mul (hγb a) (hA'b a l)]
      exact Finset.sum_congr rfl fun a _ => comp_mul hDA (hγb a) (hA'b a l)
    have e3 : ∀ a, Element S' hj (fun l => comparison D (A' a l)) h' = Element S' hj (groupAction (fun b => map i (T a b)) A') h' := by
      intro a
      have e4 : (fun l => comparison D (A' a l)) = fun l => map i (comparison δ (A a l)) :=
        funext fun l => comp_map i hi hδ.1 (hF.bA a l)
      have e5 : groupAction (fun b => map i (T a b)) A' = fun l => map i (groupAction (T a) A l) := by
        funext l; simp only [groupAction, map_sum, map_mul, hA']
      rw [e4, e5, hh', elements_baseChange hM hΦ, elements_baseChange hM hΦ, ← mem_frame hF]
    rw [e1]
    have e6 := element_linearCombination (S := S') (hj := hj) (fun a => comparison D (γ a)) (fun a l => comparison D (A' a l)) h'
    rw [e6]
    calc ∑ a, chartLift hj (comparison D (γ a)) * Element S' hj (fun l => comparison D (A' a l)) h'
        = ∑ a, chartLift hj (comparison D (γ a)) * Element S' hj (groupAction (fun b => map i (T a b)) A') h' :=
          Finset.sum_congr rfl fun a _ => by rw [e3 a]
      _ = Element S' hj (fun l => ∑ a, comparison D (γ a) * groupAction (fun b => map i (T a b)) A' l) h' := (element_linearCombination _ _ h').symm
      _ = Element S' hj (groupAction G A') h' := by rw [generator_linearCombination]
  have hwf : chartWeight S' hj f h' = chartWeight S' hj (groupAction γ A') h' := by rw [weightNorm_eq, weightNorm_eq, ← mem_frame hF' f]
  rw [weightNorm_eq, step1, step2, ← weightNorm_eq]
  refine weight_le hontoQ hF' hGb (SeriesComposition.supNorm_nonneg _) fun b => ?_
  refine supNorm_sum_le _ (fun a => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b)))
    (SeriesComposition.supNorm_nonneg _) fun a => ?_
  calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (comparison D (γ a) * map i (T a b)) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (comparison D (γ a)) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (map i (T a b)) :=
        SeriesComposition.supNorm_mul_le (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b))
    _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (γ a) * 1 := by
        rw [supNorm_map i hi]
        exact mul_le_mul (supNorm_comp_le hDA (hγb a)) (transform_isIntegral honto hF hδ a b) (SeriesComposition.supNorm_nonneg _)
          (SeriesComposition.supNorm_nonneg _)
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (γ a) := mul_one _
    _ ≤ chartWeight S' hj f h' := by rw [hwf]; exact le_weight hontoQ hF' hγb a

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
