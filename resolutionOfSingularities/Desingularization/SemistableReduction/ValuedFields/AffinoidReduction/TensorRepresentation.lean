import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SpecializationMap
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull

section
variable {k : Type u} [Field k] {P Q : Type u} [NormedField P] [NormedField Q] [Algebra k P]
  [Algebra k Q] {σ : Type}

noncomputable def fieldMap (i : P →ₐ[k] Q) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ Q :=
  { MvPowerSeries.map (i : P →+* Q) with
    commutes' := fun c => by
      simp [MvPowerSeries.algebraMap_apply, map_C] }

lemma map_apply (i : P →ₐ[k] Q) (f : MvPowerSeries σ P) :
    fieldMap i f = MvPowerSeries.map (i : P →+* Q) f := rfl

lemma tensor_representation {B : Type u} [CommRing B] [Algebra k B] (x : Q ⊗[k] B) :
    ∃ (r : ℕ) (c : Fin r → Q) (h : Fin r → B), x = ∑ s, c s ⊗ₜ[k] h s := by
  classical
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset x
  refine ⟨F.card, fun s => (F.equivFin.symm s).1.1, fun s => (F.equivFin.symm s).1.2, ?_⟩
  rw [hF, ← Finset.sum_coe_sort F]
  exact (Equiv.sum_comp F.equivFin.symm (fun i => i.1.1 ⊗ₜ[k] i.1.2)).symm

noncomputable def targetMap {B : Type u} [CommRing B] [Algebra k B] (g : B →ₐ[k] MvPowerSeries σ Q) :
    Q ⊗[k] B →ₐ[Q] MvPowerSeries σ Q :=
  Algebra.TensorProduct.lift (Algebra.ofId Q (MvPowerSeries σ Q)) g fun _ _ => Commute.all _ _

lemma sum_eq_of_tensor {B : Type u} [CommRing B] [Algebra k B] (g : B →ₐ[k] MvPowerSeries σ Q) {r : ℕ}
    (c : Fin r → Q) (h : Fin r → B) :
    targetMap g (∑ s, c s ⊗ₜ[k] h s) = ∑ s, c s • g (h s) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [targetMap, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type}

lemma isRestricted_zero : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (0 : MvPowerSeries σ Q) := fun ε hε => by
  apply Set.finite_empty.subset
  intro I hI
  simp only [Set.mem_setOf_eq, map_zero, norm_zero] at hI
  exact absurd hI (not_le.2 hε)

lemma isRestricted_finset_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → MvPowerSeries σ Q)
    (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isRestricted_map {P : Type u} [NormedField P] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPowerSeries.map i f) := fun ε hε => by
  simpa [coeff_map, hi] using hf ε hε

lemma isRestricted_linearCombination {P : Type u} [NormedField P] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {r : ℕ}
    (c : Fin r → Q) (F : Fin r → MvPowerSeries σ P) (hF : ∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (F s)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ s, c s • MvPowerSeries.map i (F s)) := by
  classical
  exact isRestricted_finset_sum _ _ fun s _ => Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_smul _ (isRestricted_map i hi (hF s))

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull
