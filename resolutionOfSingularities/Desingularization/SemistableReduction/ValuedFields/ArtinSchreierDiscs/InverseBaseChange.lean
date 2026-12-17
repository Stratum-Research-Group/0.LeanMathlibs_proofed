import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.JacobianQuotient
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma valuationCoeff_map {Q : Type u} [NormedField Q] (φ : P →+* Q) (hj : j ≤ n) (f : GlobalFrames.series n P)
    (I : AdditiveCurves.valuationVector n j →₀ ℕ) : AffineSemistableModels.coordinateValuation hj (map φ f) I = map φ (AffineSemistableModels.coordinateValuation hj f I) := by
  ext J
  rw [coeff_map]
  rfl

lemma inverse_baseChange (S : AdditiveCurves.ChartPredatum p η t j) (hj : j ≤ n) (E : AffineSemistableModels.FieldExtensionData k P)
    (S' : AdditiveCurves.ChartPredatum p (E.i.comp η) t j) (hS' : AffineSemistableModels.IsBaseChange S E S') (m : Fin j) :
    AffineSemistableModels.beta S' hj m = map (E.i : P →+* E.Q) (AffineSemistableModels.beta S hj m) := by
  unfold AffineSemistableModels.beta
  rw [hS'.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl, valuationCoeff_map]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma evalAt_subst {w : Fin j → GlobalFrames.series j P} (hw : ∀ m, GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    {b : Fin j → P} (hb : GlobalFrames.IsInDomain b) {F : GlobalFrames.series j P} (hF : IsBounded F) :
    evalAt b (subst w F) = evalAt (fun m => evalAt b (w m)) F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hb
  have hadm : IsAdmissible ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact hρ0⟩
  rw [← comp_eq_subst (fun m => (hw m).2), evalAt_comp hadm hρ0 hρ1 hρ hF]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse
