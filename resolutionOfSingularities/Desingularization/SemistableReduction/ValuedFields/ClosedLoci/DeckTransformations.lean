import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.StandardPropertyDatum
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeriesMaps
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.SeparableFlatness

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma bounded (S : ChartPredatum p ι t j) (hj : j ≤ n) (m : Fin j) : IsBounded (AffineSemistableModels.beta S hj m) :=
  hasBoundedCoeffs_of_le (fun _ => S.vc.contr _ _)

lemma baseChange_eq (S : ChartPredatum p ι t j) (hj : j ≤ n) (E : AffineSemistableModels.FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp ι) t j)
    (h : AffineSemistableModels.IsBaseChange S E S') (m : Fin j) :
    AffineSemistableModels.beta S' hj m = map (E.i : P →+* E.Q) (AffineSemistableModels.beta S hj m) := by
  unfold AffineSemistableModels.beta
  rw [h.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    ⟨t (Fin.castLE hj m), S'.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl]
  ext J
  rw [coeff_map]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isAutomorphism_X : IsAutomorphism (fun m => (X m : series j P)) :=
  ⟨fun m => ⟨isIntegral_X m, by simp⟩, by rw [SeriesComposition.jacobian_X]; simp⟩

variable [CompleteSpace P]

lemma isAdmissible_of_weight {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) : Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement.IsAdmissible w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma eval_subst {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : IsInDomain a) {f : series j P} (hf : IsBounded f) :
    evalAt a (subst w f) = evalAt (point w a) f := by
  rw [← comp_eq_subst (fun m => (hw m).2)]
  exact eval_comp (isAdmissible_of_weight hw) ha hf

end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma flat_of_separable (w β : Fin j → series j Q) (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    (hb : ∀ m, IsBounded (β m))
    (hinj : ∀ a a' : Fin j → Q, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (β m) = evalAt a' (β m)) → a = a')
    {a a' : Fin j → Q} (ha : IsInDomain a) (ha' : IsInDomain a') :
    (∀ m, evalAt a (w m) = evalAt a' (w m)) ↔
      ∀ m, evalAt a (subst w (β m) : series j Q) = evalAt a' (subst w (β m) : series j Q) := by
  simp only [eval_subst hw ha (hb _), eval_subst hw ha' (hb _)]
  refine ⟨fun h m => ?_, fun h m => ?_⟩
  · rw [show point w a = point w a' from funext h]
  · exact congrFun (hinj _ _ (mem_disk_point (isAdmissible_of_weight hw) ha) (mem_disk_point (isAdmissible_of_weight hw) ha') h) m

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma isDeckTransformation_X (S : ChartPredatum p ι t j) (hj : j ≤ n) : AffineSemistableModels.IsDeckTransformation S hj (fun m => (X m : series j P)) :=
  ⟨isAutomorphism_X, fun m => comp_X_eq_self _, fun r c h _ => by simp only [comp_X_eq_self]⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.SeparableFlatness
