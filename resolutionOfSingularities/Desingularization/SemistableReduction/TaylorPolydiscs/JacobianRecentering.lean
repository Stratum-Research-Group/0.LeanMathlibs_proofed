import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma jacobianAtOrigin_eq_constantCoeff_jacobian (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : jacobianAtOrigin f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
  unfold jacobianAtOrigin Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma constantCoeff_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finsupp.prod, map_prod]
  simp [map_pow]

lemma partialDeriv_C (b : Fin j) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h
  have := congrArg (fun F : Fin j →₀ ℕ => F b) h
  simp at this

variable [IsUltrametricDist P]

lemma jacobian_recenter (e : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) = 1 := by
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X (j := j) (P := P)
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian at h1 ⊢
  have h : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e a)) = Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    ext a b
    simp only [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, partialDeriv_C, zero_add]
  rw [h, h1]

lemma exists_uniform_bound_lt {y : Fin j → P} {c : ℝ} (hc : 0 < c) (hy : ∀ m, ‖y m‖ < c) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < c ∧ ∀ m, ‖y m‖ ≤ δ := by
  rcases isEmpty_or_nonempty (Fin j) with h | h
  · exact ⟨0, le_rfl, hc, fun m => (IsEmpty.false m).elim⟩
  · obtain ⟨m₀, hm₀⟩ := Finite.exists_max fun m => ‖y m‖
    exact ⟨‖y m₀‖, norm_nonneg _, hy m₀, hm₀⟩

variable [CompleteSpace P]

lemma evalAt_ne_zero_of_norm_lt_constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {B δ : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : Fin j → P) (hy : ∀ m, ‖y m‖ ≤ δ)
    (hlt : B * δ < ‖constantCoeff f‖) : Desingularization.NonarchimedeanAnalysis.evalTsum y f ≠ 0 := by
  have hy1 : ∀ m, ‖y m‖ < 1 := fun m => (hy m).trans_lt hδ1
  set c := constantCoeff f with hc
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨B, hf⟩
  have hg : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow δ B 1 (f - C c) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast (fun J => ?_) (fun J hJ => ?_) hδ0
    · by_cases hJ : J = 0
      · subst hJ
        rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, hc, sub_self, norm_zero]
        exact hB
      · rw [map_sub, coeff_C, if_neg hJ, sub_zero]; exact hf J
    · have hJ0 : J = 0 := by
        have : J.degree = 0 := by omega
        exact (Finsupp.degree_eq_zero_iff J).1 this
      subst hJ0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, hc, sub_self]
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hδ0 hδ1.le hy hB hg
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum y f = c + Desingularization.NonarchimedeanAnalysis.evalTsum y (f - C c) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy1 hfb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; ring
  rw [e]
  intro h0
  have : ‖c‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (f - C c)‖ := by
    rw [← norm_neg (Desingularization.NonarchimedeanAnalysis.evalTsum y _), ← eq_neg_of_add_eq_zero_left h0]
  rw [pow_one] at h1
  linarith

end

section
variable {j p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma constantCoeff_eq_zero_of_isArtinSchreierTower {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∀ m, constantCoeff (W m) = 0 := by
  induction h with
  | base v hv => exact hv.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro m
    have hA := Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le (P := E)
    have hA0 := Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.constantCoeff_eq_zero_of_admissible_zero hA
    refine constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih ?_
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hA0) hA0 (hv.2 m)

lemma isArtinSchreierTower_map {H : Type u} [NormedField H] {i : E →+* H} (hi : ∀ x, ‖i x‖ = ‖x‖) {r : ℕ}
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r w) : IsArtinSchreierTower p r fun m => map i (w m) := by
  induction h with
  | base v hv => exact IsArtinSchreierTower.base _ (Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.isAutFixingOrigin_map hi hv)
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hw0 := constantCoeff_eq_zero_of_isArtinSchreierTower hw
    have hA0 := Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.constantCoeff_eq_zero_of_admissible_zero
      (Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le (P := E))
    have e : (fun m => map i (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)) =
        fun m => (subst (fun m => map i (w m)) (subst (artinSchreierSubst p a (i π)) (map i (v m)) :
          MvPowerSeries (Fin j) H) : MvPowerSeries (Fin j) H) := by
      funext m
      rw [map_subst (hasSubst_of_constantCoeff_zero hw0),
        map_subst (hasSubst_of_constantCoeff_zero hA0)]
      simp only [Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.map_artinSchreierSubst]
    rw [e]
    refine IsArtinSchreierTower.step r _ a (i π) _ ih ?_ (by rw [hi]; exact hπ1)
      (Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.isAutFixingOrigin_map hi hv)
    intro h0; apply hπ0; rw [← norm_eq_zero, ← hi, h0, norm_zero]

end

theorem jacobianAtOrigin_comp_recenter_ne_zero {j p : ℕ} [Fact p.Prime] {E H : Type u} [NormedField E] [IsUltrametricDist E]
    [CharP E p] [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (ι : E →+* H) (hι : ∀ a, ‖ι a‖ = ‖a‖) (r : ℕ) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (hW : IsArtinSchreierTower p r W)
    (V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (hV : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V m) ∧ constantCoeff (V m) = 0) (γ : ℝ) (hγ : 0 < γ)
    (hlin : γ ≤ ‖jacobianAtOrigin V‖) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (hsmall : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))‖ < γ) :
    jacobianAtOrigin (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (map ι (subst W (V m)))) ≠ 0 := by
  have : CharP H p := charP_of_injective_ringHom ι.injective p
  set Fw : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => map ι (W m) with hFw
  set Gv : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => map ι (V m) with hGv
  have hT : IsArtinSchreierTower p r Fw := isArtinSchreierTower_map hι hW
  have hTP := Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.towerProperties_of_isArtinSchreierTower hT
  have hFa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 Fw := hTP.adm
  have hGa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 Gv := fun m => ⟨fun I => by
      simp only [hGv]; rw [coeff_map, hι]; exact (hV m).1 I, by
      simp only [hGv]; rw [constantCoeff_map, (hV m).2, map_zero, norm_zero]⟩
  have hΦ : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (map ι (subst W (V m)))) =
      fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp Fw (Gv m)) := by
    funext m
    rw [map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isArtinSchreierTower hW)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.constantCoeff_eq_zero_of_admissible_zero hFa)]
  rw [hΦ]
  obtain ⟨ρ, hρ0, hρ1, hρe⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  have hR : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρe
  have hFρ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Fw := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hFa hρ0
  have hGρ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Gv := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hGa hρ0
  have hSρ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp Fw (Gv m)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hFρ hGρ hρ0 hρ1.le
  have hJG : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Gv) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hGa m).1
  rw [jacobianAtOrigin_eq_constantCoeff_jacobian, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hR hSρ hρ0 hρ1, jacobian_recenter, mul_one, constantCoeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hFρ hGρ hρ0 hρ1]
  have hce : (fun m => constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e m)) = e := by
    funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  rw [hce, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul he (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hFρ hρ0 hρ1.le ⟨1, hJG⟩) (Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.isBounded_of_isConstantNorm hTP.jac),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hFρ hρ0 hρ1 hρe ⟨1, hJG⟩]
  refine mul_ne_zero ?_ ?_
  · have hy : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (Fw m)‖ < min γ 1 := fun m =>
      lt_min (hsmall m) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hFρ hρ0 hρ1.le hρe m).trans_lt hρ1)
    obtain ⟨δ, hδ0, hδc, hδ⟩ := exists_uniform_bound_lt (lt_min hγ zero_lt_one) hy
    refine evalAt_ne_zero_of_norm_lt_constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Gv) zero_le_one hJG hδ0 (hδc.trans_le (min_le_right _ _)) _ hδ ?_
    rw [hGv, ← Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.map_jacobian, constantCoeff_map, ← jacobianAtOrigin_eq_constantCoeff_jacobian, hι, one_mul]
    exact (hδc.trans_le (min_le_left _ _)).trans_le hlin
  · exact evalAt_ne_zero_of_norm_lt_constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Fw) (norm_nonneg _) hTP.jac.2 hρ0 hρ1 e hρe
      (mul_lt_of_lt_one_right (norm_pos_iff.2 hTP.jac.1) hρ1)

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius
