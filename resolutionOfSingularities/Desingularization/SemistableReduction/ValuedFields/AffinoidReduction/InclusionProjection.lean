import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TensorRepresentation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

lemma isRestricted_iff_isBounded (Y : ChartDatum p η t j hj κ) (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp η) t j)
    (hBC : IsBaseChange Y.S E S') {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h'' : Fin r → S'.M)
    (he : ∀ s, (h'' s : K) = h s) :
    blockBound S' hj 0 c h'' = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))) := by
  unfold blockBound
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fiber_zero, hBC.2 (h s) (h'' s) (he s), fiber_map]

noncomputable def inclusionMap (Y : ChartDatum p η t j hj κ) (E : FieldExtensionData k P) : E.Q ⊗[k] Y.S.M →ₐ[E.Q] series (n - j) E.Q :=
  targetMap ((fieldMap E.i).comp Y.Hj.ex)

noncomputable def projectionMap (Y : ChartDatum p η t j hj κ) (E : FieldExtensionData k P) : E.Q ⊗[k] Y.S.M →ₐ[E.Q] series (n - j) E.Q :=
  targetMap ((fieldMap E.i).comp (Y.T.H.ex.comp (IntermediateField.inclusion le_top)))

lemma sum_eq_left (Y : ChartDatum p η t j hj κ) (E : FieldExtensionData k P) {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    inclusionMap Y E (∑ s, c s ⊗ₜ[k] h s) = ∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.Hj.ex (h s)) := by
  rw [inclusionMap, sum_eq_of_tensor]; rfl

lemma sum_eq_right (Y : ChartDatum p η t j hj κ) (E : FieldExtensionData k P) {r : ℕ} (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    projectionMap Y E (∑ s, c s ⊗ₜ[k] h s) =
      ∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩) := by
  rw [projectionMap, sum_eq_of_tensor]; rfl

theorem subst_conditions (Y : ChartDatum p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h)
    (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S')
    (hK1 : ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h' : Fin r → S'.M),
      (∀ s, (h' s).1 = (h s).1) →
      blockBound S' hj 0 c h' = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.Hj.ex (h s))))
    (x : E.Q ⊗[k] Y.S.M) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (inclusionMap Y E x) ∧ IsBounded (projectionMap Y E x) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (projectionMap Y E x) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (inclusionMap Y E x) := by
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨r, c, h, rfl⟩ := tensor_representation x
  rw [sum_eq_left, sum_eq_right]
  refine ⟨isRestricted_linearCombination _ hiso c _ fun s => Y.Hj.restr _,
    isBounded_of_isRestricted (isRestricted_linearCombination _ hiso c _ fun s => Y.T.H.restr _), ?_⟩
  have hS' : ∀ s, (h s : K) ∈ S'.M := fun s => by rw [hBC.1]; exact (h s).2
  rw [← hK1 r c h (fun s => ⟨h s, hS' s⟩) (fun s => rfl),
    isRestricted_iff_isBounded Y E S' hBC c h (fun s => ⟨h s, hS' s⟩) (fun s => rfl)]
  exact (isBounded_subst Y htj E c h).2

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull
