import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntegralPoints
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} {E F : Type u} [NormedField E] [NormedField F] (f : E →+* F)
  (hf : ∀ x, ‖f x‖ = ‖x‖)
include hf

lemma supNorm_map (c : MvPowerSeries σ E) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (map f c) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm; simp only [coeff_map, hf]

lemma hasBoundedCoeffs_map {c : MvPowerSeries σ E} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded c) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (map f c) := by
  obtain ⟨C, hC⟩ := hc; exact ⟨C, fun I => by rw [coeff_map, hf]; exact hC I⟩

lemma isRestricted_map {c : MvPowerSeries σ E} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (map f c) := by
  intro ε hε; simpa only [coeff_map, hf] using hc ε hε

end

lemma map_coe_polynomial {E F : Type u} [NormedField E] [NormedField F] {m : ℕ} (f : E →+* F)
    (p : MvPolynomial (Fin m) E) :
    map f (p : MvPowerSeries (Fin m) E) = ((MvPolynomial.map f p : MvPolynomial (Fin m) F) :
      MvPowerSeries (Fin m) F) := by
  ext I; simp [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (Fin m) Q))

noncomputable def evalPoint (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) : H := ζ ⟨f, (hO f).2 hf⟩

noncomputable def integerCoeff : Q →+* O :=
  (MvPowerSeries.C (σ := Fin m) (R := Q)).codRestrict O (fun a => (hO _).2 (hasBoundedCoeffs_C a))

noncomputable def heightInclusion : Q →+* H := ζ.comp (integerCoeff hO)

include hζ in
lemma norm_inclusion (a : Q) : ‖heightInclusion hO ζ a‖ = ‖a‖ := by
  rw [heightInclusion, RingHom.comp_apply, hζ]; exact supNorm_C a

include hζ in
lemma norm_subst (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) : ‖evalPoint hO ζ f hf‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := hζ _

lemma subst_add {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) :
    evalPoint hO ζ (f + g) (hasBoundedCoeffs_add hf hg) = evalPoint hO ζ f hf + evalPoint hO ζ g hg := by
  rw [evalPoint, evalPoint, evalPoint, ← map_add]; rfl

lemma subst_sub {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) :
    evalPoint hO ζ (f - g) (hasBoundedCoeffs_sub hf hg) = evalPoint hO ζ f hf - evalPoint hO ζ g hg := by
  rw [evalPoint, evalPoint, evalPoint, ← map_sub]; rfl

lemma subst_mul {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) :
    evalPoint hO ζ (f * g) (hasBoundedCoeffs_mul hf hg) = evalPoint hO ζ f hf * evalPoint hO ζ g hg := by
  rw [evalPoint, evalPoint, evalPoint, ← map_mul]; rfl

lemma subst_C (a : Q) : evalPoint hO ζ (MvPowerSeries.C a) (hasBoundedCoeffs_C a) = heightInclusion hO ζ a := rfl

lemma subst_congr {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (h : f = g) :
    evalPoint hO ζ f hf = evalPoint hO ζ g (h ▸ hf) := by subst h; rfl

include hζ in
lemma subst_injective {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g)
    (h : evalPoint hO ζ f hf = evalPoint hO ζ g hg) : f = g := by
  have h0 : evalPoint hO ζ (f - g) (hasBoundedCoeffs_sub hf hg) = 0 := by rw [subst_sub hO ζ hf hg, h, sub_self]
  have := norm_subst hO ζ hζ _ (hasBoundedCoeffs_sub hf hg)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub hf hg) this.symm)

variable {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (τ l))

noncomputable def heightWeight (l : Fin m) : H := evalPoint hO ζ (τ l) (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (hτR l))

include hζ hτ in
lemma norm_generator (l : Fin m) : ‖heightWeight hO ζ hτR l‖ ≤ 1 := by
  rw [heightWeight, norm_subst hO ζ hζ]; exact supNorm_le zero_le_one (hτ l)

lemma subst_aeval (p : MvPolynomial (Fin m) Q) :
    evalPoint hO ζ (MvPolynomial.aeval τ p) (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (HullDynamics.HullPoints.isRestricted_aeval hτR p)) =
      MvPolynomial.eval₂ (heightInclusion hO ζ) (heightWeight hO ζ hτR) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    simp only [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    rfl
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, ← hp, ← hq, ← subst_add]
    exact subst_congr hO ζ _ (map_add _ _ _)
  | mul_X p l hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    have := subst_mul hO ζ (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (HullDynamics.HullPoints.isRestricted_aeval hτR p))
      (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (hτR l))
    rw [heightWeight, ← this]
    exact subst_congr hO ζ _ (by rw [map_mul, MvPolynomial.aeval_X])

include hζ hτ in
theorem subst_comp {c : MvPowerSeries (Fin m) Q} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) :
    evalPoint hO ζ (GlobalFrames.comparison τ c) (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (HullDynamics.HullPoints.isRestricted_comp hτ hτR hc)) =
      evalAt (heightWeight hO ζ hτR) (map (heightInclusion hO ζ) c) := by
  have hw := norm_generator hO ζ hζ hτ hτR
  have hι := norm_inclusion hO ζ hζ
  refine sub_eq_zero.1 (HullDynamics.HullPoints.eq_zero_of_norm_lt (B := 1) fun ε hε => ?_)
  obtain ⟨p, hp, -⟩ := HullDynamics.HullPoints.exists_polynomial_approx hc hε
  set pp : MvPowerSeries (Fin m) Q := (p : MvPowerSeries (Fin m) Q) with hpp
  have hpr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted pp := HullDynamics.HullPoints.isRestricted_coe p
  have hle : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c - pp) ≤ ε := supNorm_le hε.le fun I => (hp I).le
  have hcp : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c - pp) := HullDynamics.HullPoints.isRestricted_sub hc hpr
  have b1 := HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (HullDynamics.HullPoints.isRestricted_comp hτ hτR hcp)
  have b2 := HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (HullDynamics.HullPoints.isRestricted_aeval hτR p)
  have e1 : GlobalFrames.comparison τ c = GlobalFrames.comparison τ (c - pp) + MvPolynomial.aeval τ p := by
    rw [← Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_coe, ← HullDynamics.HullPoints.comp_add hτ hcp hpr, sub_add_cancel]
  have e2 : evalPoint hO ζ (GlobalFrames.comparison τ c) (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (HullDynamics.HullPoints.isRestricted_comp hτ hτR hc)) =
      evalPoint hO ζ (GlobalFrames.comparison τ (c - pp)) b1 + MvPolynomial.eval₂ (heightInclusion hO ζ) (heightWeight hO ζ hτR) p := by
    rw [subst_congr hO ζ _ e1, subst_add hO ζ b1 b2, subst_aeval]
  have e3 : evalAt (heightWeight hO ζ hτR) (map (heightInclusion hO ζ) c) = evalAt (heightWeight hO ζ hτR) (map (heightInclusion hO ζ) (c - pp)) +
      MvPolynomial.eval₂ (heightInclusion hO ζ) (heightWeight hO ζ hτR) p := by
    rw [map_sub, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub hw (isRestricted_map _ hι hc) (isRestricted_map _ hι hpr), hpp,
      map_coe_polynomial, HullDynamics.HullPoints.evalAt_coe, MvPolynomial.eval_map]
    ring
  rw [e2, e3, add_sub_add_right_eq_sub, mul_one]
  refine (norm_sub_le_max_of_nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_subst hO ζ hζ]
    exact (HullDynamics.HullPoints.supNorm_comp_le hτ (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs hcp)).trans hle
  · refine (HullDynamics.HullPoints.norm_evalAt_le hw (hasBoundedCoeffs_map _ hι (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs hcp))).trans ?_
    rw [supNorm_map _ hι]; exact hle

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
