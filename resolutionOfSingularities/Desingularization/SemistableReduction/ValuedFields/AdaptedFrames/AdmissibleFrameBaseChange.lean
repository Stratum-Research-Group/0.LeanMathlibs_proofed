import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrderBounds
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

include hi hΦ honto hsph in
theorem isAdmissibleFrame_baseChange {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) :
    FrobeniusLift S' hj (fun l => toModule hM (h l)) (fun a l => map i (A a l)) (fun l a => map i (B l a)) := by
  refine ⟨fun a l => hasBoundedCoeffs_map i hi (hF.bA a l), fun l a => hasBoundedCoeffs_map i hi (hF.bB l a), fun l => ?_,
    fun x hx c ρ hρ => ?_⟩
  · rw [hΦ (h l) _ rfl, hF.id l, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, lift_map, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_mul, lift_map, hΦ (h l') _ rfl]
  · rw [blockNorm_frame hx (fun a l => hasBoundedCoeffs_map i hi (hF.bA a l))]
    have e : ∀ a, Element S' hj (fun l => map i (A a l)) (fun l => toModule hM (h l)) = map i (Element S hj (A a) h) :=
      fun a => elements_baseChange hM hΦ (A a) h
    simp only [e]
    exact ⟨fun hle a => (le_order hi honto hsph hF hx c a).trans hle, order_le hi honto hsph hF hx c hρ⟩

omit [CompleteSpace Q] [IsUltrametricDist Q] [Algebra k Q] in
include honto in
lemma transform_isIntegral {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) {δ : Fin j → series j P}
    (hδ : IsDeckTransformation S hj δ) (a b : Fin r') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ l, comparison δ (A a l) * B l b) ≤ 1 := by
  set T : Fin r' → Fin r' → series j P := fun a b => ∑ l, comparison δ (A a l) * B l b with hTdef
  have hT : ∀ a b, IsBounded (T a b) := fun a b =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  have h1 := le_weight honto hF (g := T a) (fun b => hT a b) b
  have h2 : chartWeight S hj (groupAction (T a) A) h = chartWeight S hj (fun l => comparison δ (A a l)) h := by
    rw [weightNorm_eq, weightNorm_eq, ← mem_frame hF]
  have h3 := hδ.2.2 r (A a) h (fun l => hF.bA a l)
  have h4 : chartWeight S hj (A a) h ≤ 1 := by
    have e : A a = groupAction (fun b => if b = a then 1 else 0) A := by
      funext l; simp [groupAction]
    rw [e]
    refine weight_le honto hF (fun b => ?_) zero_le_one fun b => ?_
    · split_ifs
      · exact SeriesComposition.hasBoundedCoeffs_one
      · exact SeriesComposition.hasBoundedCoeffs_zero
    · split_ifs
      · rw [SeriesComposition.supNorm_one]
      · rw [SeriesComposition.supNorm_zero]; exact zero_le_one
  rw [h2, h3] at h1; linarith

omit [CompleteSpace Q] [IsUltrametricDist Q] [Algebra k Q] in
lemma remainder_zero {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hid : ∀ l, S.Φ (h l) = ∑ a, chartLift hj (B l a) * ∑ l', chartLift hj (A a l') * S.Φ (h l'))
    (k0 : Fin r) :
    Element S hj (fun l => (if k0 = l then 1 else 0) - ∑ a, B k0 a * A a l) h = 0 := by
  rw [sub_mem_elements, sub_eq_zero]
  have e1 : Element S hj (fun l => if k0 = l then (1 : series j P) else 0) h = S.Φ (h k0) := by
    unfold Element; simp [apply_ite (chartLift hj), lift_one, lift_zero]
  have e2 := element_linearCombination (S := S) (hj := hj) (fun a => B k0 a) (fun a l => A a l) h
  rw [e1, e2, hid k0]; rfl

lemma supNorm_sum_le {σ : Type} {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ Q} (hF : ∀ a, IsBounded (F a))
    {C' : ℝ} (hC : 0 ≤ C') (h : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (F a) ≤ C') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a ∈ s, F a) ≤ C' := by
  apply SeriesComposition.supNorm_le hC; intro I; rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ =>
    (SeriesComposition.norm_coeff_le_supNorm (hF a) I).trans (h a)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
