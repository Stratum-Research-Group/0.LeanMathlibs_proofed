import Desingularization.SemistableReduction.LevelSubgroups.ExtendVariables
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top) {U : FrameSetting k p η j} {F : OrthonormalFlagFrame Y.T.toTangentSetting}
  (Fr : U.DerivedFrom Y.T.toTangentSetting F)

lemma constantCoeff_levelSeries (m : Fin j) : constantCoeff (Y.w m) = 0 := (Y.st.quot.1 m).2

lemma hasSubst_levelSeries : HasSubst Y.w := hasSubst_of_constantCoeff_zero (constantCoeff_levelSeries Y)

lemma constantCoeff_extendVars (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (extendVars hj f) = constantCoeff f := by
  have h0 : SupportInBase j (0 : Fin n →₀ ℕ) := fun m hm => by simp at hm
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_extendVars, if_pos h0,
    ← coeff_zero_eq_constantCoeff_apply]
  congr 1; ext m; simp [restrictBase]

lemma hasSubst_extendVars_levelSeries : HasSubst (fun i => extendVars hj (Y.w i)) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_extendVars, constantCoeff_levelSeries]

lemma hasSubst_coordSeries : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma extendVars_subst_levelSeries (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (subst Y.w G) = subst (fun i => extendVars hj (Y.w i)) G := by
  unfold extendVars
  rw [subst_comp_subst_apply (hasSubst_levelSeries Y) (hasSubst_X_castLE hj)]

lemma subst_setting_toDisc (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst Y.T.st G = subst Y.c (extendVars hj (subst Y.w G)) := by
  rw [extendVars_subst_levelSeries, subst_comp_subst_apply (hasSubst_extendVars_levelSeries Y) (hasSubst_coordSeries Y)]
  congr 1; funext i; exact Y.w_eq i

variable (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
include hw

lemma comp_levelSeries_eq_subst (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w G = subst Y.w G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_levelSeries Y) G

include Fr in
lemma eq_zero_of_subst_coordSeries_extendVars_eq_zero {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (h : subst Y.c (extendVars hj F) = 0) : F = 0 := by
  have := completeSpace_of_frameSetting U
  obtain ⟨winv, hwinv, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hw
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hwinv
  set ρ := max ρ1 ρ2
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 h21
  have ha1' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Y.w := fun m => ⟨(ha1 m).1, (ha1 m).2.trans (le_max_left _ _)⟩
  have ha2' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ winv := fun m => ⟨(ha2 m).1, (ha2 m).2.trans (le_max_right _ _)⟩
  set G := Desingularization.NonarchimedeanAnalysis.Polydisc.comp winv F
  have hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha2' hρ0 hρ1.le hF
  have hFG : F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w G := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp ha1' ha2' hρ0 hρ1 hF]; simp only [h1]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self F).symm
  have hst : subst Y.T.st G = 0 := by rw [subst_setting_toDisc, ← comp_levelSeries_eq_subst Y hw, ← hFG, h]
  have hG0 : G = 0 := by
    have := Y.T.st_iso G hG
    rw [hst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hG this.symm
  rw [hFG, hG0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

omit hw in
lemma hasBoundedCoeffs_fiberCoeff_taylorCompleted (x' : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj (Y.tayj x') 0) :=
  ⟨‖x'‖, fun J => Y.tayj_le x' _⟩

include Fr in
theorem fiberCoeff_taylorCompleted_eq_comp_taylor (hKj : Y.Kj = Y.T.K')
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    frameCoeff hj (Y.tayj x') 0 = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have := completeSpace_of_frameSetting U
  have hxK : (x : P) ∈ Y.T.K' := by rw [← Fr.K']; exact x.2
  have hxKK : (x : P) ∈ Y.T.KK := Y.T.le₂ hxK
  have h1 : Fr.e (U.jA (inclCoeffField U x)) = Y.T.taylor ⟨x, hxKK⟩ := Fr.e_A (inclCoeffField U x) hxKK
  have h2 : Fr.e (U.jO (U.taylor x)) = subst Y.T.st ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Fr.e_O _
  have hc : U.jA (inclCoeffField U x) = U.jO (U.taylor x) := U.compat x
  have h3 : Y.T.taylor ⟨x, hxKK⟩ = subst Y.c (Y.tayj x') := by
    have := Y.taylor_eq_subst_coordSeries x' (hx ▸ hxKK)
    rw [← this]; congr 1; exact Subtype.ext hx.symm
  have h4 : Y.tayj x' = extendVars hj (frameCoeff hj (Y.tayj x') 0) :=
    (extendVars_fiberCoeff_zero hj (hOnly x' (by rw [hKj, hx]; exact hxK))).symm
  have hb1 := hasBoundedCoeffs_fiberCoeff_taylorCompleted Y x'
  obtain ⟨ρ, hρ0, hρ1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha hρ0 hρ1.le (isBounded_taylor U x)
  have key : subst Y.c (extendVars hj (frameCoeff hj (Y.tayj x') 0 - Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) = 0 := by
    rw [extendVars_sub, ← coe_substAlgHom (hasSubst_coordSeries Y), map_sub, coe_substAlgHom, ← h4, ← h3, ← h1, hc, h2,
      subst_setting_toDisc, comp_levelSeries_eq_subst Y hw, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_subst_coordSeries_extendVars_eq_zero Y Fr hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 hb2) key)

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
