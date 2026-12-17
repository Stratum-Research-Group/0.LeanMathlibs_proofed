import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IsometricGroupAction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem supNorm_le_of_chain (T : LiftedReductionData p η n n' j m) (E : FieldExtensionData k P) (Qf : K →ₐ[k] E.Q) (g₁ σ : E.Q ≃ₐ[k] E.Q)
    (hg₁ : MemValueGroup g₁) (hσ : IsIsoOver (E.i '' (T.K' : Set P)) σ) (z z' : Fin m → E.Q)
    (hz : ∀ l, ‖z l‖ ≤ 1) (hz' : ∀ l, ‖z' l‖ ≤ 1)
    (h1 : ∀ h, Qf h = g₁ (evalAt z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩))))
    (h2 : ∀ h, Qf h = σ (evalAt z' (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩))))
    {r : ℕ} (c : Fin r → E.Q) (hc : ∀ l, c l ∈ E.i '' (T.K' : Set P)) (hh : Fin r → K) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ l, g₁.symm (c l) • map (E.i : P →+* E.Q) (T.H.ex ⟨hh l, trivial⟩)) =
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ l, c l • map (E.i : P →+* E.Q) (T.H.ex ⟨hh l, trivial⟩)) := by
  obtain ⟨g'', hg''G, hg''η, hg''N⟩ := T.H.trans E z hz
  obtain ⟨g', hg'G, hg'η, hg'N⟩ := T.H.trans E z' hz'
  let hl : Fin r → (⊤ : IntermediateField k K) := fun l => ⟨hh l, trivial⟩
  let φ : E.Q ≃ₐ[k] E.Q := ((g'.trans σ).trans g₁.symm).trans g''.symm
  have hφ : IsIsoOver (Set.range fun h : (⊤ : IntermediateField k K) => E.i (η h)) φ := by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [φ, AlgEquiv.trans_apply]
      rw [isometry_symm _ (isometry_of_mem_group _ hg''G), isometry_symm _ (isometry_of_mem_group _ hg₁), hσ.1, isometry_of_mem_group _ hg'G]
    · rintro _ ⟨h, rfl⟩
      simp only [φ, AlgEquiv.trans_apply]
      rw [hg'η h, ← h2 h, h1 h, AlgEquiv.symm_apply_apply, ← hg''η h, AlgEquiv.symm_apply_apply]
  have s1 := hg''N r (fun l => g''.symm (g₁.symm (c l))) hl
  simp only [AlgEquiv.apply_symm_apply] at s1
  have s2 := T.H.inv E φ hφ r (fun l => g'.symm (c l)) hl
  have e2 : ∀ l, φ (g'.symm (c l)) = g''.symm (g₁.symm (c l)) := by
    intro l
    simp only [φ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    rw [hσ.2 _ (hc l)]
  simp only [e2] at s2
  have s3 := hg'N r (fun l => g'.symm (c l)) hl
  simp only [AlgEquiv.apply_symm_apply] at s3
  exact s1.trans (s2.trans s3.symm)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
