import Desingularization.SemistableReduction.InitialFrames.TaylorPointSubstitution
import Desingularization.SemistableReduction.InitialFrames.BoundedRenaming
import Desingularization.SemistableReduction.InitialFrames.EvaluationAtPoint
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.DeckPoints
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem extendVars_tower_eq_coordTaylor_sub_C (Y : TaylorData L) (hw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i)) (hYw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i)) (i : Fin j) :
    extendVars hj (Y.w i) = Y.tayj ⟨L.ξ (extendVarsBounded L (w₀ i) (hw i)), L.O_le _⟩ - C (L.ξ (extendVarsBounded L (w₀ i) (hw i))) := by
  set f := extendVarsBounded L (w₀ i) (hw i)
  set x : L.KKj := ⟨L.ξ f, L.O_le f⟩ with hxdef
  have hu : ((L.u i : L.K') : E.Q) = L.ξ f := L.u_eq i f rfl
  have hx : (x : E.Q) ∈ L.KK := by
    rw [show (x : E.Q) = L.ξ f from rfl, ← hu]
    exact L.le₂ (L.u i).2
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hC : MvPowerSeries.substAlgHom hcs (C (L.ξ f) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) = C (L.ξ f) := by
    have h := AlgHom.commutes (MvPowerSeries.substAlgHom (R := E.Q) hcs) (L.ξ f)
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C] at h
  have h1 : subst Y.c (extendVars hj (Y.w i)) = subst Y.c (Y.tayj x - C (L.ξ f)) := by
    rw [← Y.w_eq i, Y.st_eq i,
      show (⟨((L.u i : L.K') : E.Q), L.le₂ (L.u i).2⟩ : L.KK) = ⟨x, hx⟩ from Subtype.ext hu,
      Y.taylor_eq_subst_coordSeries x hx, ← coe_substAlgHom hcs, map_sub, hC, hu]
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj (Y.w i) - (Y.tayj x - C (L.ξ f))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension.isBounded_extendVars hj (hYw i)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨‖x‖, Y.tayj_le x⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
  have h2 : subst Y.c (extendVars hj (Y.w i) - (Y.tayj x - C (L.ξ f))) = 0 := by
    rw [← coe_substAlgHom hcs, map_sub, coe_substAlgHom, h1, sub_self]
  obtain ⟨c', hR, hc⟩ := Y.c_rad
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun m => (hR.1.1 m).2
  have hsL := Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.hasSubst_X_comp (P := E.Q) (σ := Fin n) (τ := Fin n ⊕ Fin 0) Sum.inl
  set G := extendVars hj (Y.w i) - (Y.tayj x - C (L.ξ f)) with hGdef
  have h3 : Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.rename (τ := Fin n ⊕ Fin 0) Sum.inl (subst c' G) = 0 := by
    rw [← h2]
    unfold Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.rename
    rw [subst_comp_subst_apply hsc' hsL]
    congr 1
    funext m
    rw [hc m]
  have h4 : subst c' G = 0 := by
    ext d
    rw [← Desingularization.SemistableReduction.AffinoidFrames.RenameVariables.coeff_mapDomain_rename Sum.inl_injective, h3, map_zero, map_zero]
  have h5 : G = 0 := by
    ext I
    obtain ⟨I', hI'⟩ := hR.1.2 G hGb I
    rw [h4, map_zero, norm_zero] at hI'
    rw [map_zero]
    exact norm_le_zero_iff.1 hI'
  exact sub_eq_zero.1 h5

theorem evalAt_map_tower_eq_taylorPoint_sub (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] (hw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i))
    (hYw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i)) {b : Fin j → E'.Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (i : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      Y.taylorPoint E' b (extendVarsBounded L (w₀ i) (hw i)) - E'.i (L.ξ (extendVarsBounded L (w₀ i) (hw i))) := by
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hb' : ∀ m, ‖extendByZero (n := n) b m‖ < 1 := norm_extendByZero_lt_one hb
  have hmb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.w i)) := by
    obtain ⟨C0, hC⟩ := hYw i
    exact ⟨C0, fun I => by rw [coeff_map]; exact (E'.iso _).trans_le (hC I)⟩
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero b) (extendVars hj (map (E'.i : E.Q →+* E'.Q) (Y.w i))) := by
    rw [Desingularization.SemistableReduction.AffinoidFrames.LinearRelationEvaluation.evalAt_extendVars hj hb' hmb]
    congr 1
    funext m
    exact (extendByZero_castLE hj b m).symm
  have hT : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.tayj ⟨L.ξ (extendVarsBounded L (w₀ i) (hw i)), L.O_le _⟩)) :=
    isBdd_taylorMapExt Y E' (extendVarsBounded L (w₀ i) (hw i))
  rw [e1, ← Desingularization.SemistableReduction.AffinoidFrames.LinearRelationEvaluation.map_extendVars, extendVars_tower_eq_coordTaylor_sub_C Y hw hYw i, map_sub, map_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' hT (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rfl

end
end Desingularization.SemistableReduction.AffinoidFrames.DeckPoints
