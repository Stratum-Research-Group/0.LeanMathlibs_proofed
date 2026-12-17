import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeriesLift
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) {U : UnitData k p η j} {F : OrthogonalFrame Y.T.toReductionSetting}
  (Fr : U.EquivData Y.T.toReductionSetting F)

lemma weight_const (m : Fin j) : constantCoeff (Y.w m) = 0 := (Y.st.quot.1 m).2

lemma hasSubst_weight : HasSubst Y.w := hasSubst_of_constantCoeff_zero (weight_const Y)

lemma const_lift (f : series j P) : constantCoeff (chartLift hj f) = constantCoeff f := by
  have h0 : MemSubring j (0 : Fin n →₀ ℕ) := fun m hm => by simp at hm
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lift, if_pos h0,
    ← coeff_zero_eq_constantCoeff_apply]
  congr 1
  ext m
  simp [restrict]

lemma hasSubst_lift_weight : HasSubst (fun i => chartLift hj (Y.w i)) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [const_lift, weight_const]

lemma hasSubst_const : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma lift_subst (G : series j P) : chartLift hj (subst Y.w G) = subst (fun i => chartLift hj (Y.w i)) G := by
  unfold chartLift
  rw [subst_comp_subst_apply (hasSubst_weight Y) (hasSubst_lift hj)]

lemma isStable_subst (G : series j P) : subst Y.T.st G = subst Y.c (chartLift hj (subst Y.w G)) := by
  rw [lift_subst, subst_comp_subst_apply (hasSubst_lift_weight Y) (hasSubst_const Y)]
  congr 1
  funext i
  exact Y.w_eq i

variable (hw : IsAutomorphism Y.w)
include hw

lemma comp_weight_eq (G : series j P) : comparison Y.w G = subst Y.w G := comp_eq_subst (weight_const Y) G

include Fr in
lemma subst_const_lift_injective {F : series j P} (hF : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded F) (h : subst Y.c (chartLift hj F) = 0) : F = 0 := by
  have := completeSpace U
  obtain ⟨winv, hwinv, h1, h2⟩ := isAutomorphism_inv hw
  obtain ⟨ρ1, h10, h11, ha1⟩ := isAdmissible_of_isAutomorphism hw
  obtain ⟨ρ2, h20, h21, ha2⟩ := isAdmissible_of_isAutomorphism hwinv
  set ρ := max ρ1 ρ2
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 h21
  have ha1' : IsAdmissible ρ Y.w := fun m => ⟨(ha1 m).1, (ha1 m).2.trans (le_max_left _ _)⟩
  have ha2' : IsAdmissible ρ winv := fun m => ⟨(ha2 m).1, (ha2 m).2.trans (le_max_right _ _)⟩
  set G := comparison winv F
  have hG : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded G := hasBoundedCoeffs_comp ha2' hρ0 hρ1.le hF
  have hFG : F = comparison Y.w G := by
    rw [comp_comp ha1' ha2' hρ0 hρ1 hF]
    simp only [h1]
    exact (comp_X_eq_self F).symm
  have hst : subst Y.T.st G = 0 := by rw [isStable_subst, ← comp_weight_eq Y hw, ← hFG, h]
  have hG0 : G = 0 := by
    have := Y.T.st_iso G hG
    rw [hst, supNorm_zero] at this
    exact eq_zero_of_supNorm_eq_zero hG this.symm
  rw [hFG, hG0, comp_zero]

omit hw in
lemma isBounded_coeffValuation (x' : Y.KKj) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (coordinateValuation hj (Y.tayj x') 0) :=
  ⟨‖x'‖, fun J => Y.tayj_le x' _⟩

include Fr in
theorem weight_eq_of_subst (hKj : Y.Kj = Y.T.K')
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    coordinateValuation hj (Y.tayj x') 0 = comparison Y.w ((U.taylorExpansion x : U.O) : series j P) := by
  have := completeSpace U
  have hxK : (x : P) ∈ Y.T.K' := by rw [← Fr.K']; exact x.2
  have hxKK : (x : P) ∈ Y.T.KK := Y.T.le₂ hxK
  have h1 : Fr.e (U.jA (residueFieldAlgebra U x)) = Y.T.taylorExpansion ⟨x, hxKK⟩ := Fr.e_A (residueFieldAlgebra U x) hxKK
  have h2 : Fr.e (U.jO (U.taylorExpansion x)) = subst Y.T.st ((U.taylorExpansion x : U.O) : series j P) := Fr.e_O _
  have hc : U.jA (residueFieldAlgebra U x) = U.jO (U.taylorExpansion x) := U.compat x
  have h3 : Y.T.taylorExpansion ⟨x, hxKK⟩ = subst Y.c (Y.tayj x') := by
    have := Y.coefficient_taylor x' (hx ▸ hxKK)
    rw [← this]
    congr 1
    exact Subtype.ext hx.symm
  have h4 : Y.tayj x' = chartLift hj (coordinateValuation hj (Y.tayj x') 0) :=
    (lift_coeffValuation hj (hOnly x' (by rw [hKj, hx]; exact hxK))).symm
  have hb1 := isBounded_coeffValuation Y x'
  obtain ⟨ρ, hρ0, hρ1, ha⟩ := isAdmissible_of_isAutomorphism hw
  have hb2 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison Y.w ((U.taylorExpansion x : U.O) : series j P)) :=
    hasBoundedCoeffs_comp ha hρ0 hρ1.le (hasBoundedCoeffs_taylor U x)
  have key : subst Y.c (chartLift hj (coordinateValuation hj (Y.tayj x') 0 - comparison Y.w ((U.taylorExpansion x : U.O) : series j P))) = 0 := by
    rw [lift_sub, ← coe_substAlgHom (hasSubst_const Y), map_sub, coe_substAlgHom, ← h4, ← h3, ← h1, hc,
      h2, isStable_subst, comp_weight_eq Y hw, sub_self]
  exact sub_eq_zero.1 (subst_const_lift_injective Y Fr hw (hasBoundedCoeffs_sub hb1 hb2) key)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
