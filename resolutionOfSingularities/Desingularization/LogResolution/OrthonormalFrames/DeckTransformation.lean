import Desingularization.LogResolution.OrthonormalFrames.TowerEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma comp_tower_of_isDeckTransformation {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {S : TangentModelData p ι t j}
    {hj : j ≤ n} {w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hst : IsQuotientCoordinates S hj .inv w β) (hdeck : DeckTransformProperties S hj)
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
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma shiftedPoint_injective (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) (hδ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ' m))
    (h : shiftedPoint Y E' a δ hδ = shiftedPoint Y E' a δ' hδ') : δ = δ' := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  funext m
  have e := congrFun h m
  simp only [shiftedPoint, sub_left_inj] at e
  have e2 : Y.taylorPoint E' a (baseToAllBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m))) = 0 := by
    rw [baseToAllBounded_sub _ _ (hδ m) (hδ' m), ← taylorPointHom_apply Y E' a ha, map_sub, taylorPointHom_apply, taylorPointHom_apply, e, sub_self]
  have h1 := norm_taylorPoint_sub_le Y E' hρ0 hρ1 hρ (baseToAllBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)))
  rw [e2, zero_sub, norm_neg, E'.iso, L.ξ_iso, supNorm_baseToAllBounded] at h1
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (δ m - δ' m)
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (δ m - δ' m) = 0 := by nlinarith
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)) h0)

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints
