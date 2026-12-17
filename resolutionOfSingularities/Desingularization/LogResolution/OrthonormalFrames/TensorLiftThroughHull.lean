import Desingularization.LogResolution.OrthonormalFrames.TensorLift
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma blockNorm_eq_supNorm_restrictToFiber_of_isBaseChange (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp η) t j)
    (hBC : IsBaseChange Y.S E S') {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h'' : Fin r → S'.M)
    (he : ∀ s, (h'' s : K) = h s) :
    blockNorm S' hj 0 c h'' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
  unfold blockNorm
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fiberAt_zero_eq_restrictToFiber, hBC.2 (h s) (h'' s) (he s), restrictToFiber_map]

noncomputable def tensorLiftThroughLevelHull (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P) : E.Q ⊗[k] Y.S.M →ₐ[E.Q] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
  tensorLift ((mapAlgHom E.i).comp Y.Hj.ex)

noncomputable def tensorLiftThroughFieldHull (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P) : E.Q ⊗[k] Y.S.M →ₐ[E.Q] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
  tensorLift ((mapAlgHom E.i).comp (Y.T.H.ex.comp (IntermediateField.inclusion le_top)))

lemma tensorLiftThroughLevelHull_sum_tmul (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P) {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    tensorLiftThroughLevelHull Y E (∑ s, c s ⊗ₜ[k] h s) = ∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.Hj.ex (h s)) := by
  rw [tensorLiftThroughLevelHull, tensorLift_sum_tmul]; rfl

lemma tensorLiftThroughFieldHull_sum_tmul (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P) {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    tensorLiftThroughFieldHull Y E (∑ s, c s ⊗ₜ[k] h s) =
      ∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩) := by
  rw [tensorLiftThroughFieldHull, tensorLift_sum_tmul]; rfl

theorem supNorm_tensorLiftThroughFieldHull_le (Y : DescentLevel p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h)
    (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S')
    (hK1 : ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h' : Fin r → S'.M),
      (∀ s, (h' s).1 = (h s).1) →
      blockNorm S' hj 0 c h' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.Hj.ex (h s))))
    (x : E.Q ⊗[k] Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (tensorLiftThroughLevelHull Y E x) ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (tensorLiftThroughFieldHull Y E x) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (tensorLiftThroughFieldHull Y E x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (tensorLiftThroughLevelHull Y E x) := by
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨r, c, h, rfl⟩ := exists_eq_sum_tmul x
  rw [tensorLiftThroughLevelHull_sum_tmul, tensorLiftThroughFieldHull_sum_tmul]
  refine ⟨isRestricted_sum_smul_map _ hiso c _ fun s => Y.Hj.restr _,
    hasBoundedCoeffs_of_isRestricted (isRestricted_sum_smul_map _ hiso c _ fun s => Y.T.H.restr _), ?_⟩
  have hS' : ∀ s, (h s : K) ∈ S'.M := fun s => by rw [hBC.1]; exact (h s).2
  rw [← hK1 r c h (fun s => ⟨h s, hS' s⟩) (fun s => rfl),
    blockNorm_eq_supNorm_restrictToFiber_of_isBaseChange Y E S' hBC c h (fun s => ⟨h s, hS' s⟩) (fun s => rfl)]
  exact (supNorm_hull_combination_le_restrictToFiber Y htj E c h).2

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift
