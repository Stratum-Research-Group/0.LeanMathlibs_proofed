import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrameOfList
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

theorem hull_point_of_sameBlock (S : ChartPredatum p η t j) (hj : j ≤ n) (H : NormalHull η S.M B₀ (n - j))
    (e : Fin (n - j) ≃ valuationVector n j) (Ψ : S.M →ₐ[k] series (n - j) P) (hO : LiesOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)))
    {a' : Fin j → P} (hsb : IsInSameBlock S hj 0 a') :
    ∃ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) ∧
      ∀ h, evalAt (polynomialExtension hj a') (S.Φ h) = evalAt ζ (H.ex h) := by
  have ha' : IsInDomain a' := hsb.1.2.1
  obtain ⟨ζ, hζ1, hζ⟩ := hull_point H.ex H.restr H.coord (pointHom S (polynomialExtension hj a') (norm_extension_lt hj ha'))
    (fun s c => by
      rw [sum_finset_eq_sum_fin s (fun h => c h * _), sum_finset_eq_sum_fin s (fun h => c h • H.ex h)]
      simp only [pointEvalHom_apply]
      refine (norm_point_le S hj hsb _ _).trans (le_of_eq ?_)
      exact hull_supNorm S H e Ψ hO hΨ _ _)
  exact ⟨ζ, hζ1, fun h => hζ h⟩

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind} (Y : ChartDatum p η t j hj κ)

theorem partner_eq (hbig : LargeAction k P) (hP : polynomialHom Y.S hj) {d : ℕ} (h' : Fin d → Y.S.M)
    (A : Matrix (Fin d) (Fin d) Y.Kj) (γ : Fin (n - j) → Fin d → P) (hγ1 : ∀ m b, ‖γ m b‖ ≤ 1)
    (hX : ∀ m, (X m : series (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l))
    {a' a'' : Fin j → P} (h1 : IsInSameBlock Y.S hj 0 a') (h2 : IsInSameBlock Y.S hj 0 a'')
    (hz : ∀ b, ‖∑ l, (A b l : P) * evalAt (polynomialExtension hj a'') (Y.S.Φ (h' l)) -
      ∑ l, (A b l : P) * evalAt (polynomialExtension hj a') (Y.S.Φ (h' l))‖ < 1) : a' = a'' := by
  obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
  obtain ⟨ζ', hζ'1, hζ'⟩ := hull_point_of_sameBlock Y.S hj Y.Hj e Ψ hO hΨ h1
  obtain ⟨ζ'', hζ''1, hζ''⟩ := hull_point_of_sameBlock Y.S hj Y.Hj e Ψ hO hΨ h2
  refine separated_of_close hbig Y.S hj hP Y.Hj e Ψ hO hΨ h1.1.2.1 h2.1.2.1 hζ'1 hζ''1 hζ' hζ'' ?_
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hz
  have hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (Y.Hj.ex h) := Y.Hj.restr
  have hYr : ∀ b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ l, (A b l : P) • Y.Hj.ex (h' l)) := fun b =>
    isRestriction_sum _ _ _ fun l _ => hr _
  have hev : ∀ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) → ∀ m, evalAt ζ (X m) =
      ∑ b, γ m b * ∑ l, (A b l : P) * evalAt ζ (Y.Hj.ex (h' l)) := fun ζ hζ m => by
    rw [hX m, eval_sum_smul _ _ _ hζ fun b _ => hYr b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eval_sum_smul _ _ _ hζ fun l _ => hr _]
  intro l
  rw [← eval_X ζ'' l, ← eval_X ζ' l, hev ζ'' hζ''1, hev ζ' hζ'1, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun b _ => ?_) hρ1
  rw [← mul_sub, norm_mul]
  simp only [← hζ', ← hζ'']
  exact (mul_le_of_le_one_left (norm_nonneg _) (hγ1 l b)).trans (hρ b)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
