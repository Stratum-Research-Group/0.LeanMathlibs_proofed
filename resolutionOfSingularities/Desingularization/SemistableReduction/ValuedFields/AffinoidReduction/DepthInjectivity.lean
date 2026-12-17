import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LiftWeight
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma comp_weight {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (hP : LargeAction k P) {S : ChartPredatum p ι t j}
    {hj : j ≤ n} {w β : Fin j → series j P} (hst : IsTowerLevel S hj .inv w β) (hdeck : DeckTransformationProperties S hj)
    {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) (m : Fin j) : comparison δ (w m) = w m := by
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hAdm⟩ := isAdmissible_of_isAutomorphism hδ.1
  have hwb : IsBounded (w m) := (hst.quot.1 m).1.isBounded
  have hcb := hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hwb
  refine sub_eq_zero.1 (eq_zero_of_forall_evalAt_eq_zero_of_large hP (hasBoundedCoeffs_sub hcb hwb) fun b hb => ?_)
  obtain ⟨ρb, hρb0, hρb1, hρb⟩ := exists_radius hb
  rw [eval_sub hb hcb hwb, evalAt_comp (isAdmissible_mono hAdm (le_max_left ρ ρb)) (le_max_of_le_left hρ0)
    (max_lt hρ1 hρb1) (fun l => (hρb l).trans (le_max_right _ _)) hwb]
  have hS := hdeck.same δ hδ b hb
  have hw := (hst.sep b _ hb hS.1.2.1).2 hS
  rw [← hw m, sub_self]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

lemma depth_injective (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} (ha : IsInDomain a)
    {δ δ' : Fin j → series j P} (hδ : ∀ m, IsBounded (δ m)) (hδ' : ∀ m, IsBounded (δ' m))
    (h : deckPoint Y E' a δ hδ = deckPoint Y E' a δ' hδ') : δ = δ' := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  funext m
  have e := congrFun h m
  simp only [deckPoint, sub_left_inj] at e
  have e2 : Y.coordinate E' a (LiftedPoints L (δ m - δ' m) (hasBoundedCoeffs_sub (hδ m) (hδ' m))) = 0 := by
    rw [lift_sub _ _ (hδ m) (hδ' m), ← substHom_apply Y E' a ha, map_sub, substHom_apply, substHom_apply, e,
      sub_self]
  have h1 := supNorm_subst_sub_le Y E' hρ0 hρ1 hρ (LiftedPoints L (δ m - δ' m) (hasBoundedCoeffs_sub (hδ m) (hδ' m)))
  rw [e2, zero_sub, norm_neg, E'.iso, L.ξ_iso, supNorm_lift] at h1
  have hs := supNorm_nonneg (δ m - δ' m)
  have h0 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - δ' m) = 0 := by nlinarith
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub (hδ m) (hδ' m)) h0)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
