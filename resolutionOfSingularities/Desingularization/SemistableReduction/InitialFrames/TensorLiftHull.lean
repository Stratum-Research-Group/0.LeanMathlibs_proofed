import Desingularization.SemistableReduction.InitialFrames.TensorLift
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}

lemma fiberNorm_zero_eq_supNorm_sum_restrictFiber (Y : LevelData p η t j hj κ) (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp η) t j)
    (hBC : IsBaseChange Y.S E S') {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h'' : Fin r → S'.M)
    (he : ∀ s, (h'' s : K) = h s) :
    fiberCombinationSupNorm S' hj 0 c h'' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.S.Φ (h s)))) := by
  unfold fiberCombinationSupNorm
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fiberAt_zero, hBC.2 (h s) (h'' s) (he s), restrictFiber_map]

noncomputable def tensorLiftLevelHull (Y : LevelData p η t j hj κ) (E : BigIsometricExtension k P) : E.Q ⊗[k] Y.S.M →ₐ[E.Q] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
  tensorLift ((mapAlgHom E.i).comp Y.Hj.ex)

noncomputable def tensorLiftFullHull (Y : LevelData p η t j hj κ) (E : BigIsometricExtension k P) : E.Q ⊗[k] Y.S.M →ₐ[E.Q] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
  tensorLift ((mapAlgHom E.i).comp (Y.T.H.ex.comp (IntermediateField.inclusion le_top)))

lemma tensorLiftLevelHull_sum_tmul (Y : LevelData p η t j hj κ) (E : BigIsometricExtension k P) {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    tensorLiftLevelHull Y E (∑ s, c s ⊗ₜ[k] h s) = ∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.Hj.ex (h s)) := by
  rw [tensorLiftLevelHull, tensorLift_sum_tmul]; rfl

lemma tensorLiftFullHull_sum_tmul (Y : LevelData p η t j hj κ) (E : BigIsometricExtension k P) {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    tensorLiftFullHull Y E (∑ s, c s ⊗ₜ[k] h s) =
      ∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩) := by
  rw [tensorLiftFullHull, tensorLift_sum_tmul]; rfl

theorem isRestr_levelHull_and_supN_fullHull_le (Y : LevelData p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h)
    (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S')
    (hK1 : ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h' : Fin r → S'.M),
      (∀ s, (h' s).1 = (h s).1) →
      fiberCombinationSupNorm S' hj 0 c h' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.Hj.ex (h s))))
    (x : E.Q ⊗[k] Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (tensorLiftLevelHull Y E x) ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (tensorLiftFullHull Y E x) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (tensorLiftFullHull Y E x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (tensorLiftLevelHull Y E x) := by
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨r, c, h, rfl⟩ := exists_eq_sum_tmul x
  rw [tensorLiftLevelHull_sum_tmul, tensorLiftFullHull_sum_tmul]
  refine ⟨isRestr_sum_smul_map _ hiso c _ fun s => Y.Hj.restr _,
    isBounded_of_isRestricted (isRestr_sum_smul_map _ hiso c _ fun s => Y.T.H.restr _), ?_⟩
  have hS' : ∀ s, (h s : K) ∈ S'.M := fun s => by rw [hBC.1]; exact (h s).2
  rw [← hK1 r c h (fun s => ⟨h s, hS' s⟩) (fun s => rfl),
    fiberNorm_zero_eq_supNorm_sum_restrictFiber Y E S' hBC c h (fun s => ⟨h s, hS' s⟩) (fun s => rfl)]
  exact (supNorm_hull_le_supNorm_restrictFiber Y htj E c h).2

end
end Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls
