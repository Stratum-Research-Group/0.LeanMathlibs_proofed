import Desingularization.SemistableReduction.InitialFrames.TowerTaylorPoint
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.DeckPoints
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma comp_invariantCoordinate_eq_self {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {S : PowerSeriesModel p ι t j}
    {hj : j ≤ n} {w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hst : IsQuotientCoordinates S hj .inv w β) (hdeck : DeckProperties S hj)
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hAdm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ.1
  have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := (hst.quot.1 m).1.hasBoundedCoeffs
  have hcb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hwb
  refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hcb hwb) fun b hb => ?_)
  obtain ⟨ρb, hρb0, hρb1, hρb⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hcb hwb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hAdm (le_max_left ρ ρb)) (le_max_of_le_left hρ0)
    (max_lt hρ1 hρb1) (fun l => (hρb l).trans (le_max_right _ _)) hwb]
  have hS := hdeck.same δ hδ b hb
  have hw := (hst.sep b _ hb hS.1.2.1).2 hS
  rw [← hw m, sub_self]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma eq_of_deformedPoint_eq (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) (hδ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ' m))
    (h : deformedPoint Y E' a δ hδ = deformedPoint Y E' a δ' hδ') : δ = δ' := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  funext m
  have e := congrFun h m
  simp only [deformedPoint, sub_left_inj] at e
  have e2 : Y.taylorPoint E' a (extendVarsBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m))) = 0 := by
    rw [extendVarsBounded_sub _ _ (hδ m) (hδ' m), ← taylorPointRingHom_apply Y E' a ha, map_sub, taylorPointRingHom_apply, taylorPointRingHom_apply, e, sub_self]
  have h1 := norm_taylorPoint_sub_embedding_le Y E' hρ0 hρ1 hρ (extendVarsBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)))
  rw [e2, zero_sub, norm_neg, E'.iso, L.ξ_iso, supNorm_extendVarsBounded] at h1
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (δ m - δ' m)
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (δ m - δ' m) = 0 := by nlinarith
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)) h0)

end
end Desingularization.SemistableReduction.AffinoidFrames.DeckPoints
