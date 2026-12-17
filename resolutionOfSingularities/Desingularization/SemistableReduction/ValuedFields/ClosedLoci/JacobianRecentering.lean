import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerMap
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma linear_eq_constantCoeff (f : Fin j → series j P) : linearPart f = constantCoeff (jacobian f) := by
  unfold linearPart jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]
  simp

lemma constantCoeff_comp (τ : Fin j → series j P) (f : series j P) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, eval_eq_tsum]
  congr 1
  funext I
  congr 1
  rw [coeff_zero_eq_constantCoeff_apply, monomialSet, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, Finsupp.prod, map_prod]
  simp [map_pow]

lemma partialDeriv_C (b : Fin j) (c : P) : pairing b (C c : series j P) = 0 := by
  ext K
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_C, if_neg, mul_zero, map_zero]
  intro h
  have := congrArg (fun F : Fin j →₀ ℕ => F b) h
  simp at this

variable [IsUltrametricDist P]

lemma jacobian_recenter (e : Fin j → P) : jacobian (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e) = 1 := by
  have h1 := jacobian_X (j := j) (P := P)
  unfold jacobian at h1 ⊢
  have h : (Matrix.of fun a b => pairing b (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e a)) =
      Matrix.of fun a b => pairing b (X a : series j P) := by
    ext a b
    simp only [Matrix.of_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, pderiv_add, partialDeriv_C, zero_add]
  rw [h, h1]

lemma exists_pos_delta {y : Fin j → P} {c : ℝ} (hc : 0 < c) (hy : ∀ m, ‖y m‖ < c) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < c ∧ ∀ m, ‖y m‖ ≤ δ := by
  rcases isEmpty_or_nonempty (Fin j) with h | h
  · exact ⟨0, le_rfl, hc, fun m => (IsEmpty.false m).elim⟩
  · obtain ⟨m₀, hm₀⟩ := Finite.exists_max fun m => ‖y m‖
    exact ⟨‖y m₀‖, norm_nonneg _, hy m₀, hm₀⟩

variable [CompleteSpace P]

lemma eval_ne_zero (f : series j P) {B δ : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : Fin j → P) (hy : ∀ m, ‖y m‖ ≤ δ)
    (hlt : B * δ < ‖constantCoeff f‖) : evalAt y f ≠ 0 := by
  have hy1 : ∀ m, ‖y m‖ < 1 := fun m => (hy m).trans_lt hδ1
  set c := constantCoeff f with hc
  have hfb : IsBounded f := ⟨B, hf⟩
  have hg : filtration δ B 1 (f - C c) := by
    refine mem_filtration_of_support (fun J => ?_) (fun J hJ => ?_) hδ0
    · by_cases hJ : J = 0
      · subst hJ
        rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, hc, sub_self, norm_zero]
        exact hB
      · rw [map_sub, coeff_C, if_neg hJ, sub_zero]
        exact hf J
    · have hJ0 : J = 0 := by
        have : J.degree = 0 := by omega
        exact (Finsupp.degree_eq_zero_iff J).1 this
      subst hJ0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, hc, sub_self]
  have h1 := norm_evalAt_of_mem_filtration hδ0 hδ1.le hy hB hg
  have e : evalAt y f = c + evalAt y (f - C c) := by
    rw [eval_sub hy1 hfb (hasBoundedCoeffs_C c), eval_C]
    ring
  rw [e]
  intro h0
  have : ‖c‖ = ‖evalAt y (f - C c)‖ := by
    rw [← norm_neg (evalAt y _), ← eq_neg_of_add_eq_zero_left h0]
  rw [pow_one] at h1
  linarith

end

section
variable {j p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma tower_constantCoeff_zero {r : ℕ} {W : Fin j → series j E} (h : IsTower p r W) :
    ∀ m, constantCoeff (W m) = 0 := by
  induction h with
  | base v hv => exact hv.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro m
    have hA := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_aeval p hp.out.one_lt.le a hπ1.le (P := E)
    have hA0 := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_const_zero hA
    refine constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih ?_
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hA0) hA0 (hv.2 m)

lemma tower_map {H : Type u} [NormedField H] {i : E →+* H} (hi : ∀ x, ‖i x‖ = ‖x‖) {r : ℕ}
    {w : Fin j → series j E} (h : IsTower p r w) : IsTower p r fun m => map i (w m) := by
  induction h with
  | base v hv => exact IsTower.base _ (Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.automorphism_map hi hv)
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hw0 := tower_constantCoeff_zero hw
    have hA0 := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_const_zero
      (Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_aeval p hp.out.one_lt.le a hπ1.le (P := E))
    have e : (fun m => map i (subst w (subst (artinSchreier p a π) (v m) : series j E) : series j E)) =
        fun m => (subst (fun m => map i (w m)) (subst (artinSchreier p a (i π)) (map i (v m)) :
          MvPowerSeries (Fin j) H) : MvPowerSeries (Fin j) H) := by
      funext m
      rw [map_subst (hasSubst_of_constantCoeff_zero hw0),
        map_subst (hasSubst_of_constantCoeff_zero hA0)]
      simp only [Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.map_rootSet]
    rw [e]
    refine IsTower.step r _ a (i π) _ ih ?_ (by rw [hi]; exact hπ1)
      (Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.automorphism_map hi hv)
    intro h0
    apply hπ0
    rw [← norm_eq_zero, ← hi, h0, norm_zero]

end

theorem linear_recenter_ne_zero {j p : ℕ} [Fact p.Prime] {E H : Type u} [NormedField E] [IsUltrametricDist E]
    [CharP E p] [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (ι : E →+* H) (hι : ∀ a, ‖ι a‖ = ‖a‖) (r : ℕ) (W : Fin j → series j E) (hW : IsTower p r W)
    (V : Fin j → series j E) (hV : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (V m) ∧ constantCoeff (V m) = 0) (γ : ℝ) (hγ : 0 < γ)
    (hlin : γ ≤ ‖linearPart V‖) (e : Fin j → H) (he : IsInDomain e)
    (hsmall : ∀ m, ‖evalAt e (map ι (W m))‖ < γ) :
    linearPart (fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e) (map ι (subst W (V m)))) ≠ 0 := by
  have : CharP H p := charP_of_injective_ringHom ι.injective p
  set Fw : Fin j → series j H := fun m => map ι (W m) with hFw
  set Gv : Fin j → series j H := fun m => map ι (V m) with hGv
  have hT : IsTower p r Fw := tower_map hι hW
  have hTP := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.tensorProduct_of_tower hT
  have hFa : IsAdmissible 0 Fw := hTP.adm
  have hGa : IsAdmissible 0 Gv := fun m => ⟨fun I => by
      simp only [hGv]; rw [coeff_map, hι]; exact (hV m).1 I, by
      simp only [hGv]; rw [constantCoeff_map, (hV m).2, map_zero, norm_zero]⟩
  have hΦ : (fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e) (map ι (subst W (V m)))) =
      fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e) (comparison Fw (Gv m)) := by
    funext m
    rw [map_subst (hasSubst_of_constantCoeff_zero (tower_constantCoeff_zero hW)),
      comp_eq_subst (Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_const_zero hFa)]
  rw [hΦ]
  obtain ⟨ρ, hρ0, hρ1, hρe⟩ := exists_radius he
  have hR : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e) := isAdmissible_recenter hρ1.le hρe
  have hFρ : IsAdmissible ρ Fw := isAdmissible_mono hFa hρ0
  have hGρ : IsAdmissible ρ Gv := isAdmissible_mono hGa hρ0
  have hSρ : IsAdmissible ρ (fun m => comparison Fw (Gv m)) := isAdmissible_comp hFρ hGρ hρ0 hρ1.le
  have hJG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (jacobian Gv) := isIntegral_jacobian fun m => (hGa m).1
  rw [linear_eq_constantCoeff, jacobian_comp hR hSρ hρ0 hρ1, jacobian_recenter, mul_one, constantCoeff_comp, jacobian_comp hFρ hGρ hρ0 hρ1]
  have hce : (fun m => constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e m)) = e := by
    funext m
    simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
  rw [hce, eval_mul he (hasBoundedCoeffs_comp hFρ hρ0 hρ1.le ⟨1, hJG⟩)
      (Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isBounded_of_isLocallyConstant hTP.jac),
    evalAt_comp hFρ hρ0 hρ1 hρe ⟨1, hJG⟩]
  refine mul_ne_zero ?_ ?_
  · have hy : ∀ m, ‖evalAt e (Fw m)‖ < min γ 1 := fun m =>
      lt_min (hsmall m) ((norm_evalAt_le hFρ hρ0 hρ1.le hρe m).trans_lt hρ1)
    obtain ⟨δ, hδ0, hδc, hδ⟩ := exists_pos_delta (lt_min hγ zero_lt_one) hy
    refine eval_ne_zero (jacobian Gv) zero_le_one hJG hδ0 (hδc.trans_le (min_le_right _ _)) _ hδ ?_
    rw [hGv, ← Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.map_jacobian, constantCoeff_map, ← linear_eq_constantCoeff, hι, one_mul]
    exact (hδc.trans_le (min_le_left _ _)).trans_le hlin
  · exact eval_ne_zero (jacobian Fw) (norm_nonneg _) hTP.jac.2 hρ0 hρ1 e hρe
      (mul_lt_of_lt_one_right (norm_pos_iff.2 hTP.jac.1) hρ1)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness
