import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrobeniusLift
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}

lemma hasBoundedCoeffs_comparisonMap (m : Fin j) : IsBounded (beta S hj m) := hasBoundedCoeffs_coeffSeq hj (hasBoundedCoeffs_Phi S _) 0

lemma deck_inv {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) :
    ∃ σ' : Fin j → series j P, IsDeckTransformation S hj σ' ∧ (∀ m, comparison δ (σ' m) = X m) ∧ ∀ m, comparison σ' (δ m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := SeriesComposition.isAutomorphism_inv hδ.1
  refine ⟨σ', ⟨hσ, fun m => ?_, fun r c h hc => ?_⟩, h1, h2⟩
  · conv_lhs => rw [← hδ.2.1 m]
    rw [comp_comp hσ hδ.1 (hasBoundedCoeffs_comparisonMap m), funext h2, SeriesComposition.comp_X_eq_self]
  · have := hδ.2.2 r (fun s => comparison σ' (c s)) h (fun s => hasBoundedCoeffs_comp hσ (hc s))
    rw [← this]
    congr 1
    funext s
    rw [comp_comp hδ.1 hσ (hc s), funext h1, SeriesComposition.comp_X_eq_self]

lemma deck_congr {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ} {f g : Fin r → series j P}
    (hf : ∀ l, IsBounded (f l)) (hg : ∀ l, IsBounded (g l)) {h : Fin r → S.M} (hfg : Element S hj f h = Element S hj g h) :
    Element S hj (fun l => comparison δ (f l)) h = Element S hj (fun l => comparison δ (g l)) h := by
  have h0 : Element S hj (fun l => f l - g l) h = 0 := by rw [sub_mem_elements, hfg, sub_self]
  have hb : ∀ l, IsBounded (f l - g l) := fun l => SeriesComposition.hasBoundedCoeffs_sub (hf l) (hg l)
  have w := hδ.2.2 r (fun l => f l - g l) h hb
  rw [weightNorm_eq, weightNorm_eq, h0, SeriesComposition.supNorm_zero] at w
  have hz := SeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_element (hj := hj) (fun l => hasBoundedCoeffs_comp hδ.1 (hb l)) h) w
  have e : (fun l => comparison δ (f l - g l)) = fun l => comparison δ (f l) - comparison δ (g l) :=
    funext fun l => comp_sub hδ.1 (hf l) (hg l)
  rw [e, sub_mem_elements, sub_eq_zero] at hz
  exact hz

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

lemma blockBound_le_of_isDeckTransformation (hA : HasFrobeniusLift S hj) {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) {x : Fin j → P}
    (hx : IsInDomain x) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockBound S hj x c h ≤ blockBound S hj (fun m => evalAt x (δ m)) c h := by
  obtain ⟨r', A, B, hF⟩ := hA r h
  set y : Fin j → P := fun m => evalAt x (δ m) with hy
  have hyD : IsInDomain y := mem_domain_eval hδ.1 hx
  set γ : Fin r' → series j P := fun a => ∑ l, C (c l) * B l a with hγdef
  have hγ : ∀ a, IsBounded (γ a) := fun a =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => SeriesComposition.hasBoundedCoeffs_mul (SeriesComposition.hasBoundedCoeffs_C _) (hF.bB l a)
  set T : Fin r' → Fin r' → series j P := fun a b => ∑ l, comparison δ (A a l) * B l b with hTdef
  have hT : ∀ a b, IsBounded (T a b) := fun a b =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  have hTle : ∀ a b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T a b) ≤ 1 := by
    intro a b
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
  set G : Fin r' → series j P := fun b => ∑ a, comparison δ (γ a) * T a b with hGdef
  have hG : ∀ b, IsBounded (G b) := fun b =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b)
  have e1 : Element S hj (fun l => C (c l)) h = Element S hj (groupAction γ A) h := mem_frame hF _
  have key : Element S hj (fun l => C (c l)) h = Element S hj (groupAction G A) h := by
    have e2 := deck_congr hδ (f := fun l => C (c l)) (g := groupAction γ A) (fun l => SeriesComposition.hasBoundedCoeffs_C _)
      (hasBoundedCoeffs_generator hγ hF.bA) e1
    simp only [SeriesComposition.comp_C] at e2
    rw [e2]
    have e3 : (fun l => comparison δ (groupAction γ A l)) = fun l => ∑ a, comparison δ (γ a) * comparison δ (A a l) := by
      funext l
      rw [groupAction, comp_sum hδ.1 _ _ fun a => SeriesComposition.hasBoundedCoeffs_mul (hγ a) (hF.bA a l)]
      exact Finset.sum_congr rfl fun a _ => comp_mul hδ.1 (hγ a) (hF.bA a l)
    have e4 : ∀ a, Element S hj (fun l => comparison δ (A a l)) h = Element S hj (groupAction (T a) A) h := fun a =>
      mem_frame hF _
    rw [e3, element_linearCombination]
    calc ∑ a, chartLift hj (comparison δ (γ a)) * Element S hj (fun l => comparison δ (A a l)) h
        = ∑ a, chartLift hj (comparison δ (γ a)) * Element S hj (groupAction (T a) A) h :=
          Finset.sum_congr rfl fun a _ => by rw [e4 a]
      _ = Element S hj (fun l => ∑ a, comparison δ (γ a) * groupAction (T a) A l) h := (element_linearCombination _ _ h).symm
      _ = Element S hj (groupAction G A) h := by rw [generator_linearCombination]
  have hbx : blockBound S hj x c h = blockBound S hj x (fun l => evalAt x (groupAction G A l)) h := by
    rw [blockNorm_const, blockNorm_eval hx (fun l => SeriesComposition.hasBoundedCoeffs_C _), key,
      blockNorm_eval hx (hasBoundedCoeffs_generator hG hF.bA)]
  have hby : blockBound S hj y c h = blockBound S hj y (fun l => evalAt y (groupAction γ A l)) h := by
    rw [blockNorm_const, blockNorm_eval hyD (fun l => SeriesComposition.hasBoundedCoeffs_C _), e1,
      blockNorm_eval hyD (hasBoundedCoeffs_generator hγ hF.bA)]
  have hρ := blockNorm_nonneg (S := S) (hj := hj) y c h
  have hγy : ∀ a, ‖evalAt y (γ a)‖ ≤ blockBound S hj y c h := by
    rw [hby]; exact (blockNorm_generator hF hγ hyD (blockNorm_nonneg y _ h)).1 le_rfl
  rw [hbx]
  refine (blockNorm_generator hF hG hx hρ).2 fun b => ?_
  rw [hGdef, eval_sum hx _ _ fun a => SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [SeriesComposition.eval_mul hx (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b), eval_comp hδ.1 hx (hγ a), norm_mul]
  have hTx : ‖evalAt x (T a b)‖ ≤ 1 :=
    (SeriesComposition.norm_eval_le (fun m => (hx m).le) _ (hT a b)).trans (hTle a b)
  calc ‖evalAt y (γ a)‖ * ‖evalAt x (T a b)‖ ≤ blockBound S hj y c h * 1 :=
        mul_le_mul (hγy a) hTx (norm_nonneg _) hρ
    _ = _ := mul_one _

theorem isInSameBlock_of_isDeckTransformation (hA : HasFrobeniusLift S hj) {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) {x : Fin j → P}
    (hx : IsInDomain x) : IsInSameBlock S hj x fun m => evalAt x (δ m) := by
  obtain ⟨σ', hσ, h1, h2⟩ := deck_inv hδ
  have hyD := mem_domain_eval hδ.1 hx
  have hback : (fun m => evalAt (fun m => evalAt x (δ m)) (σ' m)) = x := by
    funext m; rw [← eval_comp hδ.1 hx (hσ.1.1 m).1.isBounded, h1, SeriesComposition.eval_X]
  refine ⟨⟨hx, hyD, fun m => ?_⟩, fun r c h => le_antisymm (blockBound_le_of_isDeckTransformation honto hA hδ hx c h) ?_⟩
  · rw [← eval_comp hδ.1 hx (hasBoundedCoeffs_comparisonMap m), hδ.2.1 m]
  · have := blockBound_le_of_isDeckTransformation honto hA hσ hyD c h
    rwa [hback] at this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
