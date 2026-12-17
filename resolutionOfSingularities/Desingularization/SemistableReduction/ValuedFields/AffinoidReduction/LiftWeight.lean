import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SubstitutionComposition
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RenameVariables
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RecursiveLift
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

theorem lift_weight (Y : TowerLayer L) (hw : ∀ i, IsBounded (w₀ i)) (hYw : ∀ i, IsBounded (Y.w i)) (i : Fin j) :
    chartLift hj (Y.w i) = Y.tayj ⟨L.ξ (LiftedPoints L (w₀ i) (hw i)), L.O_le _⟩ - C (L.ξ (LiftedPoints L (w₀ i) (hw i))) := by
  set f := LiftedPoints L (w₀ i) (hw i)
  set x : L.KKj := ⟨L.ξ f, L.O_le f⟩ with hxdef
  have hu : ((L.u i : L.K') : E.Q) = L.ξ f := L.u_eq i f rfl
  have hx : (x : E.Q) ∈ L.KK := by
    rw [show (x : E.Q) = L.ξ f from rfl, ← hu]; exact L.le₂ (L.u i).2
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hC : substAlgHom hcs (C (L.ξ f) : series n E.Q) = C (L.ξ f) := by
    have := AlgHom.commutes (substAlgHom (R := E.Q) hcs) (L.ξ f)
    rwa [algebraMap_powerSeries, algebraMap_powerSeries] at this
  have h1 : subst Y.c (chartLift hj (Y.w i)) = subst Y.c (Y.tayj x - C (L.ξ f)) := by
    rw [← Y.w_eq i, Y.st_eq i,
      show (⟨((L.u i : L.K') : E.Q), L.le₂ (L.u i).2⟩ : L.KK) = ⟨x, hx⟩ from Subtype.ext hu,
      Y.coeff_eq_expansion x hx, ← coe_substAlgHom hcs, map_sub, hC, hu]
  have hGb : IsBounded (chartLift hj (Y.w i) - (Y.tayj x - C (L.ξ f))) :=
    hasBoundedCoeffs_sub (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.hasBoundedCoeffs_lift hj (hYw i)) (hasBoundedCoeffs_sub ⟨‖x‖, Y.tayj_le x⟩ (hasBoundedCoeffs_C _))
  have h2 : subst Y.c (chartLift hj (Y.w i) - (Y.tayj x - C (L.ξ f))) = 0 := by
    rw [← coe_substAlgHom hcs, map_sub, coe_substAlgHom, h1, sub_self]
  obtain ⟨c', hR, hc⟩ := Y.c_rad
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun m => (hR.1.1 m).2
  have hsL := Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity.hasSubst_rename (P := E.Q) (σ := Fin n) (τ := Fin n ⊕ Fin 0) Sum.inl
  set G := chartLift hj (Y.w i) - (Y.tayj x - C (L.ξ f)) with hGdef
  have h3 : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity.reindex (τ := Fin n ⊕ Fin 0) Sum.inl (subst c' G) = 0 := by
    rw [← h2]
    unfold Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity.reindex
    rw [subst_comp_subst_apply hsc' hsL]
    congr 1; funext m; rw [hc m]
  have h4 : subst c' G = 0 := by
    ext d
    rw [← Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity.coeff_rename_map Sum.inl_injective, h3, map_zero, map_zero]
  have h5 : G = 0 := by
    ext I
    obtain ⟨I', hI'⟩ := hR.1.2 G hGb I
    rw [h4, map_zero, norm_zero] at hI'
    rw [map_zero]; exact norm_le_zero_iff.1 hI'
  exact sub_eq_zero.1 h5

theorem weight_apply (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] (hw : ∀ i, IsBounded (w₀ i))
    (hYw : ∀ i, IsBounded (Y.w i)) {b : Fin j → E'.Q} (hb : IsInDomain b) (i : Fin j) :
    evalAt b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      Y.coordinate E' b (LiftedPoints L (w₀ i) (hw i)) - E'.i (L.ξ (LiftedPoints L (w₀ i) (hw i))) := by
  have : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  have hb' : ∀ m, ‖baseExtension (n := n) b m‖ < 1 := extendByZero_apply_of_lt hb
  have hmb : IsBounded (map (E'.i : E.Q →+* E'.Q) (Y.w i)) := by
    obtain ⟨C0, hC⟩ := hYw i
    exact ⟨C0, fun I => by rw [coeff_map]; exact (E'.iso _).trans_le (hC I)⟩
  have e1 : evalAt b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      evalAt (baseExtension b) (chartLift hj (map (E'.i : E.Q →+* E'.Q) (Y.w i))) := by
    rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PolynomialRelationLift.eval_lift hj hb' hmb]
    congr 1; funext m; exact (extendByZero_castLE hj b m).symm
  have hT : IsBounded (map (E'.i : E.Q →+* E'.Q) (Y.tayj ⟨L.ξ (LiftedPoints L (w₀ i) (hw i)), L.O_le _⟩)) :=
    hasBoundedCoeffs_truncation Y E' (LiftedPoints L (w₀ i) (hw i))
  rw [e1, ← Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PolynomialRelationLift.map_lift, lift_weight Y hw hYw i, map_sub, map_C, eval_sub hb' hT (hasBoundedCoeffs_C _), eval_C]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
