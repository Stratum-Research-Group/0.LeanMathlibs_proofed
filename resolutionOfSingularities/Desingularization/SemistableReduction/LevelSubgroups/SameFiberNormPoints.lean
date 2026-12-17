import Desingularization.SemistableReduction.LevelSubgroups.BoundedFrames
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

theorem exists_evalTsum_expansion_of_sameFiberNorm (S : PowerSeriesModel p η t j) (hj : j ≤ n) (H : PolydiscHull η S.M B₀ (n - j))
    (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : HasResiduePolydisc H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFrameVariables (j := j) (S.Φ h)))
    {a' : Fin j → P} (hsb : HasSameFiberSupNorms S hj 0 a') :
    ∃ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a') (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (H.ex h) := by
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  obtain ⟨ζ, hζ1, hζ⟩ := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.exists_eq_evalTsum_of_norm_sum_le_supNorm H.ex H.restr H.coord (evalMonoidHom S (extendBasePoint hj a') (norm_extendBasePoint_lt_one hj ha'))
    (fun s c => by
      rw [sum_finset_eq_sum_fin s (fun h => c h * _), sum_finset_eq_sum_fin s (fun h => c h • H.ex h)]
      simp only [evalMonoidHom_apply]
      refine (norm_sum_evalTsum_le_supNorm_restrictFiber S hj hsb _ _).trans (le_of_eq ?_)
      exact supNorm_sum_restrictFiber_eq_expansion S H e Ψ hO hΨ _ _)
  exact ⟨ζ, hζ1, fun h => hζ h⟩

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind} (Y : LevelData p η t j hj κ)

theorem eq_of_sameFiberNorm_of_norm_frame_sub_lt_one (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hP : IsFiberPreservingUnderIsometries Y.S hj) {d : ℕ} (h' : Fin d → Y.S.M)
    (A : Matrix (Fin d) (Fin d) Y.Kj) (γ : Fin (n - j) → Fin d → P) (hγ1 : ∀ m b, ‖γ m b‖ ≤ 1)
    (hX : ∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l))
    {a' a'' : Fin j → P} (h1 : HasSameFiberSupNorms Y.S hj 0 a') (h2 : HasSameFiberSupNorms Y.S hj 0 a'')
    (hz : ∀ b, ‖∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a'') (Y.S.Φ (h' l)) -
      ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a') (Y.S.Φ (h' l))‖ < 1) : a' = a'' := by
  obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
  obtain ⟨ζ', hζ'1, hζ'⟩ := exists_evalTsum_expansion_of_sameFiberNorm Y.S hj Y.Hj e Ψ hO hΨ h1
  obtain ⟨ζ'', hζ''1, hζ''⟩ := exists_evalTsum_expansion_of_sameFiberNorm Y.S hj Y.Hj e Ψ hO hΨ h2
  refine eq_of_hullPoints_norm_sub_lt_one hbig Y.S hj hP Y.Hj e Ψ hO hΨ h1.1.2.1 h2.1.2.1 hζ'1 hζ''1 hζ' hζ'' ?_
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (Y.Hj.ex h) := Y.Hj.restr
  have hYr : ∀ b, Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ l, (A b l : P) • Y.Hj.ex (h' l)) := fun b =>
    Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.isRestricted_sum_smul _ _ _ fun l _ => hr _
  have hev : ∀ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum ζ (X m) =
      ∑ b, γ m b * ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum ζ (Y.Hj.ex (h' l)) := fun ζ hζ m => by
    rw [hX m, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ fun b _ => hYr b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ fun l _ => hr _]
  intro l
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ζ'' l, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ζ' l, hev ζ'' hζ''1, hev ζ' hζ'1, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun b _ => ?_) hρ1
  rw [← mul_sub, norm_mul]
  simp only [← hζ', ← hζ'']
  exact (mul_le_of_le_one_left (norm_nonneg _) (hγ1 l b)).trans (hρ b)

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
