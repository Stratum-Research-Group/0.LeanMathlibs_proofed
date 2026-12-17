import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.RadicialFreeEvaluation
import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance Desingularization.SemistableReduction.AffinoidFrames.RenameVariables

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

lemma RenameVariables.extendVars_eq_rename {n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    extendVars hj f = rename (Fin.castLE hj) f := rfl

lemma RenameVariables.isInt_and_constantCoeff_map_of_norm_eq {n : ℕ} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f ∧ constantCoeff f = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map φ f) ∧ constantCoeff (map φ f) = 0 :=
  ⟨isInt_map_of_norm_le_one φ (fun x hx => by rw [hφ]; exact hx) hf.1, by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf.2, map_zero]⟩

lemma RenameVariables.isBdd_map_of_norm_eq {σ : Type} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hφ]; exact hC I⟩

theorem layersProjectionSurjective_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hTL : UniversalPolydiscs.TowerProperties.{u} p) : LayersProjectionSurjective k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β _ _ _ _ _ hSt E L Y
  obtain ⟨r, hr⟩ := hSt.tow
  have hYw := Y.tow r hr
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hM : UniversalPolydiscs.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hL := hTL j E.Q hM r Y.w hYw
  have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w m) ∧ constantCoeff (Y.w m) = 0 := hL.1.1
  obtain ⟨c', hR, hc⟩ := Y.c_rad
  have hcI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' m) ∧ constantCoeff (c' m) = 0 :=
    fun m => ⟨fun I => (hR.1.1 m).1 I, (hR.1.1 m).2⟩
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun m => (hcI m).2
  have hsU := hasSubst_X_comp (P := E.Q) (Fin.castLE hj)
  have hsL := hasSubst_X_comp (P := E.Q) (σ := Fin n) (τ := Fin n ⊕ Fin 0) Sum.inl
  have hsw : HasSubst Y.w := hasSubst_of_constantCoeff_zero fun m => (hwI m).2
  have hst : ∀ i, Y.st' i = Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.rename Sum.inl (subst c' (extendVars hj (Y.w i))) := by
    intro i
    rw [Y.w_eq i]
    unfold Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.rename
    rw [subst_comp_subst_apply hsc' hsL]
    congr 1; funext m; rw [hc m]
  have hcA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c' := fun m => ⟨(hcI m).1, by rw [(hcI m).2, norm_zero]⟩
  refine ⟨fun g hg => ?_, fun E' z hz => ?_⟩
  · have e1 : subst Y.st' g = Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.rename Sum.inl (subst c' (extendVars hj (subst Y.w g))) := by
      have hA : HasSubst (fun i => extendVars hj (Y.w i)) := hasSubst_of_constantCoeff_zero fun i =>
        constantCoeff_subst_eq_zero hsU (fun s => constantCoeff_X _) (hwI i).2
      have hB : HasSubst (fun i => subst c' (extendVars hj (Y.w i))) := hasSubst_of_constantCoeff_zero fun i =>
        constantCoeff_subst_eq_zero hsc' (fun m => (hcI m).2)
          (constantCoeff_subst_eq_zero hsU (fun s => constantCoeff_X _) (hwI i).2)
      have s1 : extendVars hj (subst Y.w g) = subst (fun i => extendVars hj (Y.w i)) g :=
        subst_comp_subst_apply hsw hsU g
      have s2 : subst c' (subst (fun i => extendVars hj (Y.w i)) g) =
          subst (fun i => subst c' (extendVars hj (Y.w i))) g :=
        subst_comp_subst_apply hA hsc' g
      have s3 : Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.rename Sum.inl (subst (fun i => subst c' (extendVars hj (Y.w i))) g) =
          subst (fun i => Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.rename (τ := Fin n ⊕ Fin 0) Sum.inl (subst c' (extendVars hj (Y.w i)))) g :=
        subst_comp_subst_apply hB hsL g
      rw [funext hst, s1, s2, s3]
    obtain ⟨hgb, hgs⟩ := hL.2.1 g hg
    have hub := AnalyticFrames.PointwiseOrthonormalFrame.isBdd_extendVars hj hgb
    have hcb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c' (extendVars hj (subst Y.w g))) := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hcI m).2)]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hcA le_rfl zero_le_one hub
    have hcs : Desingularization.NonarchimedeanAnalysis.supNorm (subst c' (extendVars hj (subst Y.w g))) = Desingularization.NonarchimedeanAnalysis.supNorm (extendVars hj (subst Y.w g)) := by
      apply le_antisymm
      · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hcI m).2)]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hcA le_rfl zero_le_one hub
      · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_
        obtain ⟨I', hI'⟩ := hR.1.2 _ hub I
        exact hI'.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hcb I')
    rw [e1, supN_rename Sum.inl_injective hcb, hcs, AnalyticFrames.PointwiseOrthonormalFrame.supN_extendVars hj hgb, hgs]
  · have : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
    have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
    set ι' : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q)
    have hι' : ∀ x, ‖ι' x‖ = ‖x‖ := E'.iso
    have hc := (hL.2.2.2 E'.Q ι' hι').2.2 E'.big.ac z hz
    have hne : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι' (Y.w m)) = z m}.Nonempty := by
      rw [← Set.encard_ne_zero, hc]
      exact_mod_cast pow_ne_zero r hp.out.ne_zero
    obtain ⟨b, hb, hbz⟩ := hne
    set b' : Fin n → E'.Q := fun m => if h : (m : ℕ) < j then b ⟨m, h⟩ else 0
    have hb' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' := by
      intro m; simp only [b']; split_ifs
      · exact hb _
      · simp
    have hbb : (fun m : Fin j => b' (Fin.castLE hj m)) = b := by
      funext m; simp [b', m.2]
    obtain ⟨a0, ha0, ha0e⟩ := exists_evalAt_map_eq_of_isRadicialFreeSubst E.big E'.big ι' hι' hR hb'
    refine ⟨Sum.elim a0 (fun x => x.elim0), ?_, fun i => ?_⟩
    · rintro (m | x)
      · exact ha0 m
      · exact x.elim0
    have hcF : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι' (c' l)) ∧ constantCoeff (map ι' (c' l)) = 0 := fun l =>
      isInt_and_constantCoeff_map_of_norm_eq ι' hι' (hcI l)
    have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι' (extendVars hj (Y.w i))) :=
      isBdd_map_of_norm_eq ι' hι' (AnalyticFrames.PointwiseOrthonormalFrame.isBdd_extendVars hj (hwI i).1.hasBoundedCoeffs)
    rw [hst i, map_rename, evalAt_rename Sum.inl_injective]
    simp only [Sum.elim_inl]
    rw [map_subst hsc', evalAt_subst hcF ha0 hwb, funext ha0e, extendVars_eq_rename, map_rename,
      evalAt_rename (Fin.castLE_injective hj), hbb, hbz]

end Desingularization.SemistableReduction.AffinoidFrames
