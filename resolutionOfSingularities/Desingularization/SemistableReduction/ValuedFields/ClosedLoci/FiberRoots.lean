import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberPolynomial
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberPolynomial

variable {j : ℕ}

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma isIntegral_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j E) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_C {c : E} (hc : ‖c‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c : series j E) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma coeff_zero_subst {W V : Fin j → series j E} (hW : baseRing W) (hV : baseRing V) : baseRing fun m => subst W (V m) := by
  intro m
  have h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (GlobalFrames.comparison W (V m)) ∧ ‖constantCoeff (GlobalFrames.comparison W (V m))‖ ≤ 0 :=
    isAdmissible_comp (hW.isAdmissible le_rfl) (hV.isAdmissible le_rfl) le_rfl zero_le_one m
  rw [comp_eq_subst (fun m => (hW m).2)] at h
  exact ⟨h.1, norm_le_zero_iff.1 h.2⟩

lemma fiberPolynomial_apply (p : ℕ) (a : Fin j) (π : E) : artinSchreier p a π a = X a ^ p - C (π ^ (p - 1)) * X a := by
  simp [artinSchreier]

lemma roots_ne (p : ℕ) {a m : Fin j} (π : E) (hm : m ≠ a) : artinSchreier p a π m = X m := by
  simp [artinSchreier, hm]

lemma coeff_zero_fiberPolynomial {p : ℕ} (hp : 1 ≤ p) (a : Fin j) {π : E} (hπ : ‖π‖ ≤ 1) : baseRing (artinSchreier p a π) := by
  intro m
  rcases eq_or_ne m a with rfl | hm
  · rw [fiberPolynomial_apply]
    refine ⟨(integralSubring j E).sub_mem ((integralSubring j E).pow_mem (isIntegral_X m) p)
      ((integralSubring j E).mul_mem (isIntegral_C ?_) (isIntegral_X m)), ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
    · simp [zero_pow (by omega : p ≠ 0)]
  · rw [roots_ne p π hm]; exact ⟨isIntegral_X m, by simp⟩

lemma automorphism_coeff_zero {v : Fin j → series j E} (hv : autIdentityComponent v) : baseRing v := fun m => ⟨(hv.1.1 m).1, hv.2 m⟩

theorem baseRing_of_isTower {p : ℕ} (hp : 1 ≤ p) {r : ℕ} {W : Fin j → series j E} (h : IsTower p r W) : baseRing W := by
  induction h with
  | base v hv => exact automorphism_coeff_zero hv
  | step r w a π v _ _ hπ1 hv ih => exact coeff_zero_subst ih (coeff_zero_subst (coeff_zero_fiberPolynomial hp a hπ1.le) (automorphism_coeff_zero hv))

lemma evalAt_zero (f : series j E) : evalAt (0 : Fin j → E) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0]
  · rw [monomial_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin j → E) I = 0 := by
      unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
      exact Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)])
    rw [this, mul_zero]

variable [CompleteSpace E]

theorem automorphism_inv {v : Fin j → series j E} (hv : autIdentityComponent v) : ∃ v' : Fin j → series j E, baseRing v' ∧
    (∀ m, subst v (v' m) = X m) ∧ ∀ m, subst v' (v m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := isAutomorphism_inv hv.1
  have hvA := automorphism_coeff_zero hv
  have h0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have := congrArg (evalAt (0 : Fin j → E)) (h1 m)
    rw [evalAt_comp (hvA.isAdmissible le_rfl) le_rfl zero_lt_one (fun _ => by simp) (hσ.1 m).1.isBounded,
      eval_X] at this
    have e0 : (fun m => evalAt (0 : Fin j → E) (v m)) = 0 := by
      funext m; rw [evalAt_zero, hvA m |>.2]; rfl
    rw [e0, evalAt_zero] at this
    exact this
  refine ⟨σ', fun m => ⟨(hσ.1 m).1, h0 m⟩, fun m => ?_, fun m => ?_⟩
  · rw [← comp_eq_subst hv.2]; exact h1 m
  · rw [← comp_eq_subst h0]; exact h2 m

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : E →+* H)

noncomputable def eval (W : Fin j → series j E) (e : Fin j → H) : Fin j → H :=
  fun m => evalAt e (map ι (W m))

def fiber (W : Fin j → series j E) (z : Fin j → H) : Set (Fin j → H) := {e | IsInDomain e ∧ eval ι W e = z}

variable {ι}

lemma eval_mem_disk_of_mem (hι : iso ι) {W : Fin j → series j E} (hW : baseRing W) {e : Fin j → H} (he : IsInDomain e) :
    IsInDomain (eval ι W e) := eval_mem_disk (coeff_zero_map ι hι hW) he

lemma eval_inverse (hι : iso ι) {W V : Fin j → series j E} (hW : baseRing W) (hV : baseRing V)
    (h : ∀ m, subst W (V m) = X m) {e : Fin j → H} (he : IsInDomain e) : eval ι V (eval ι W e) = e := by
  funext m
  show evalAt (fun m => evalAt e (map ι (W m))) (map ι (V m)) = e m
  rw [← eval_subst ι hι hW (hV m).1.isBounded he, h m, map_X, eval_X]

lemma eval_injective (hι : iso ι) {W V : Fin j → series j E} (hW : baseRing W) (hV : baseRing V)
    (h : ∀ m, subst W (V m) = X m) {e e' : Fin j → H} (he : IsInDomain e) (he' : IsInDomain e')
    (hee : eval ι W e = eval ι W e') : e = e' := by
  rw [← eval_inverse hι hW hV h he, ← eval_inverse hι hW hV h he', hee]

lemma eval_root (_hι : iso ι) (p : ℕ) (a : Fin j) (π : E) {y : Fin j → H} (hy : IsInDomain y) :
    eval ι (artinSchreier p a π) y = toValuation p a (ι π) y := by
  funext m
  simp only [eval, toValuation]
  rcases eq_or_ne m a with rfl | hm
  · rw [if_pos rfl, fiberPolynomial_apply, map_sub (map ι), map_pow (map ι), map_mul (map ι), map_X, map_C,
      eval_sub hy (hasBoundedCoeffs_pow (hasBoundedCoeffs_X _) p) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _)),
      eval_pow hy (hasBoundedCoeffs_X _), eval_mul hy (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), eval_C, eval_X,
      map_pow ι]
  · rw [if_neg hm, roots_ne p π hm, map_X, eval_X]

lemma eval_iterate (hι : iso ι) {p : ℕ} (hp : 1 ≤ p) {w : Fin j → series j E} (hw : baseRing w) (a : Fin j)
    {π : E} (hπ : ‖π‖ ≤ 1) {v : Fin j → series j E} (hv : baseRing v) {e : Fin j → H} (he : IsInDomain e) :
    eval ι (fun m => subst w (subst (artinSchreier p a π) (v m))) e = eval ι v (toValuation p a (ι π) (eval ι w e)) := by
  have hy : IsInDomain (eval ι w e) := eval_mem_disk_of_mem hι hw he
  have hASv := coeff_zero_subst (coeff_zero_fiberPolynomial hp a hπ) hv
  funext m
  show evalAt e (map ι (subst w (subst (artinSchreier p a π) (v m)))) = _
  rw [eval_subst ι hι hw (hASv m).1.isBounded he]
  show evalAt (eval ι w e) (map ι (subst (artinSchreier p a π) (v m))) = _
  rw [eval_subst ι hι (coeff_zero_fiberPolynomial hp a hπ) (hv m).1.isBounded hy]
  show evalAt (eval ι (artinSchreier p a π) (eval ι w e)) (map ι (v m)) = _
  rw [eval_root hι p a π hy]; rfl

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberPolynomial
