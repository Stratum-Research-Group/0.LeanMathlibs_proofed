import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BaseChange
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}

lemma blockNorm_frame {x : Fin j → P} (hx : IsInDomain x) {r r' : ℕ} {A : Matrix (Fin r') (Fin r) (series j P)}
    (hA : ∀ a l, IsBounded (A a l)) (c : Fin r' → P) (h : Fin r → S.M) :
    blockBound S hj x (fun l => ∑ a, c a * evalAt x (A a l)) h =
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a, c a • fiberAt hj x (Element S hj (A a) h)) := by
  have e : (fun l => ∑ a, c a * evalAt x (A a l)) =
      fun l => evalAt x (groupAction (fun a => C (c a)) A l) := by
    funext l
    rw [show groupAction (fun a => C (c a)) A l = ∑ a, C (c a) * A a l from rfl,
      eval_sum hx _ _ fun a => SeriesComposition.hasBoundedCoeffs_mul (SeriesComposition.hasBoundedCoeffs_C _) (hA a l)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [SeriesComposition.eval_mul hx (SeriesComposition.hasBoundedCoeffs_C _) (hA a l), SeriesComposition.eval_C]
  rw [e, blockNorm_eval hx (hasBoundedCoeffs_generator (fun a => SeriesComposition.hasBoundedCoeffs_C _) hA)]
  congr 1
  have e2 := element_linearCombination (S := S) (hj := hj) (fun a => C (c a)) (fun a l => A a l) h
  rw [show groupAction (fun a => C (c a)) A = fun l => ∑ a, C (c a) * A a l from rfl]
  refine (congrArg (fiberAt hj x) e2).trans ?_
  rw [fiberAt_sum hj hx _ _ (fun a => SeriesComposition.hasBoundedCoeffs_C _) fun a => hasBoundedCoeffs_element (fun l => hA a l) h]
  simp only [SeriesComposition.eval_C]

lemma evalAt_sub_const {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) {x : Fin j → P} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hx : ∀ m, ‖x m‖ ≤ ρ) : ‖evalAt x g - constantCoeff g‖ ≤ ρ := by
  have hxD : IsInDomain x := fun m => (hx m).trans_lt h1
  rw [← SeriesComposition.eval_C x (constantCoeff g), ← SeriesComposition.eval_sub hxD hg.isBounded (SeriesComposition.hasBoundedCoeffs_C _)]
  apply SeriesComposition.norm_tsum_le_of_le h0
  intro I
  by_cases hI : I = 0
  · subst hI; simpa using h0
  · rw [norm_mul]
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro hd; exact hI ((Finsupp.degree_eq_zero_iff I).1 hd)
    have hcI : ‖coeff I (g - C (constantCoeff g))‖ ≤ 1 := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact hg I
    calc ‖coeff I (g - C (constantCoeff g))‖ * ‖SeriesComposition.monomial x I‖ ≤ 1 * ρ ^ I.degree :=
          mul_le_mul hcI (SeriesComposition.norm_monomial_le h0 hx I) (norm_nonneg _) zero_le_one
      _ ≤ ρ := by rw [one_mul]; exact pow_le_of_le_one h0 h1.le (by omega)

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

omit [Algebra k P] in
lemma supNorm_le_of_points {g : series j P} (hg : IsBounded g) {C' : ℝ} (hC : ∀ x, IsInDomain x → ‖evalAt x g‖ ≤ C') :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g ≤ C' := by
  by_contra hlt; push_neg at hlt
  obtain ⟨x, hx, hgt⟩ := exists_eval_gt honto hg (ε := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g - C') (by linarith)
  have := hC x hx; linarith

lemma frame_isIntegral {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) (a : Fin r') (I : valuationVector n j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (coordinateValuation hj (Element S hj (A a) h) I) := by
  have hb := hasBoundedCoeffs_coeffSeq hj (hasBoundedCoeffs_element (hj := hj) (fun l => hF.bA a l) h) I
  have hle : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj (Element S hj (A a) h) I) ≤ 1 := by
    apply supNorm_le_of_points honto hb
    intro x hx
    have h1 : ‖evalAt x (coordinateValuation hj (Element S hj (A a) h) I)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (fiberAt hj x (Element S hj (A a) h)) := by
      rw [← coeff_fiberAt]
      exact SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberAt hj hx (hasBoundedCoeffs_element (fun l => hF.bA a l) h)) _
    have h2 := (hF.on x hx (fun b => if b = a then 1 else 0) 1 zero_le_one).2 fun b => by
      split_ifs <;> simp
    rw [blockNorm_frame hx hF.bA] at h2
    have e : (∑ b, (if b = a then (1 : P) else 0) • fiberAt hj x (Element S hj (A b) h)) =
        fiberAt hj x (Element S hj (A a) h) := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e] at h2; linarith
  exact fun J => (SeriesComposition.norm_coeff_le_supNorm hb J).trans hle

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
