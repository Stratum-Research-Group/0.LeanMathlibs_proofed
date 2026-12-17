import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SmallPowerNorm
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralJacobian
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

abbrev residueField (F : Type u) [NormedField F] [IsUltrametricDist F] := IsLocalRing.ResidueField (stalk F)
noncomputable abbrev reducedSeries (F : Type u) [NormedField F] [IsUltrametricDist F] : stalk F →+* residueField F :=
  IsLocalRing.residue (stalk F)

noncomputable def lowerBound (f : GlobalFrames.series m F) : MvPowerSeries (Fin m) (stalk F) := fun I =>
  if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, mem_integers.2 h⟩ else 0

noncomputable abbrev subalgebra (F : Type u) [NormedField F] [IsUltrametricDist F] (m : ℕ) :
    MvPowerSeries (Fin m) (stalk F) →+* GlobalFrames.series m F := map (stalk F).subtype

lemma coeff_lowOrder (f : GlobalFrames.series m F) (I) (h : ‖coeff I f‖ ≤ 1) : ((coeff I (lowerBound f) : stalk F) : F) = coeff I f := by
  show ((lowerBound f I : stalk F) : F) = _
  simp [lowerBound, h]

lemma sub_lowOrder {f : GlobalFrames.series m F} (hf : IntegralityCondition f) : subalgebra F m (lowerBound f) = f := by
  ext I; rw [coeff_map]; exact coeff_lowOrder f I (hf I)

lemma lowOrder_sub (g : MvPowerSeries (Fin m) (stalk F)) : lowerBound (subalgebra F m g) = g := by
  ext I
  rw [coeff_lowOrder _ _ (by rw [coeff_map]; exact mem_integers.1 (coeff I g).2), coeff_map]; rfl

lemma isIntegral_sub (g : MvPowerSeries (Fin m) (stalk F)) : IntegralityCondition (subalgebra F m g) := fun I => by
  rw [coeff_map]; exact mem_integers.1 (coeff I g).2

lemma sub_injective : Function.Injective (subalgebra F m) := fun a b h => by
  rw [← lowOrder_sub a, ← lowOrder_sub b, h]

lemma lowOrder_add {f g : GlobalFrames.series m F} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : lowerBound (f + g) = lowerBound f + lowerBound g :=
  sub_injective (by rw [map_add, sub_lowOrder hf, sub_lowOrder hg, sub_lowOrder (fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I)))])

lemma lowOrder_mul {f g : GlobalFrames.series m F} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : lowerBound (f * g) = lowerBound f * lowerBound g :=
  sub_injective (by rw [map_mul, sub_lowOrder hf, sub_lowOrder hg, sub_lowOrder (hasIntegralCoeffs_mul hf hg)])

noncomputable def reduction (f : GlobalFrames.series m F) : MvPowerSeries (Fin m) (residueField F) := map (reducedSeries F) (lowerBound f)

lemma reduction_add {f g : GlobalFrames.series m F} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : reduction (f + g) = reduction f + reduction g := by
  rw [reduction, lowOrder_add hf hg, map_add]; rfl

lemma reduction_mul {f g : GlobalFrames.series m F} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : reduction (f * g) = reduction f * reduction g := by
  rw [reduction, lowOrder_mul hf hg, map_mul]; rfl

lemma isIntegral_add {f g : GlobalFrames.series m F} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → GlobalFrames.series m F) (h : ∀ i ∈ s, IntegralityCondition (f i)) :
    IntegralityCondition (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegral_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → GlobalFrames.series m F) (h : ∀ i ∈ s, IntegralityCondition (f i)) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := lowOrder_sub (F := F) (m := m) 0
    rw [map_zero] at this
    simp [reduction, this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduction_add (h a (Finset.mem_insert_self a s)) (isIntegral_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma coeff_reduction (f : GlobalFrames.series m F) (I) : coeff I (reduction f) = reducedSeries F (coeff I (lowerBound f)) := by
  rw [reduction, coeff_map]

lemma reduction_eq_zero {f : GlobalFrames.series m F} (h : ∀ I, ‖coeff I f‖ < 1) : reduction f = 0 := by
  ext I
  rw [coeff_reduction, map_zero]
  by_contra hne
  have := (residue_ne_zero_iff _).1 hne
  rw [coeff_lowOrder f I (h I).le] at this
  exact absurd this (h I).ne

lemma norm_eq_one_of_reduction_ne_zero {f : GlobalFrames.series m F} (hf : IntegralityCondition f) {I} (h : coeff I (reduction f) ≠ 0) :
    ‖coeff I f‖ = 1 := by
  rw [coeff_reduction] at h
  have := (residue_ne_zero_iff _).1 h
  rwa [coeff_lowOrder f I (hf I)] at this

lemma reduction_monomial (J : Fin m →₀ ℕ) :
    reduction (MvPowerSeries.monomial J (1 : F) : GlobalFrames.series m F) = MvPowerSeries.monomial J (1 : residueField F) := by
  classical
  ext I
  rw [coeff_reduction, coeff_monomial]
  have hI : ‖coeff I (MvPowerSeries.monomial J (1 : F) : GlobalFrames.series m F)‖ ≤ 1 := by
    rw [coeff_monomial]; split_ifs <;> simp
  have : coeff I (lowerBound (MvPowerSeries.monomial J (1 : F) : GlobalFrames.series m F)) = if I = J then 1 else 0 := by
    apply Subtype.ext; rw [coeff_lowOrder _ _ hI, coeff_monomial]; split_ifs <;> rfl
  rw [this]; split_ifs <;> simp

lemma reduction_polynomial {f : GlobalFrames.series m F} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    ∃ q : MvPolynomial (Fin m) (residueField F), (q : MvPowerSeries (Fin m) (residueField F)) = reduction f := by
  classical
  set S := (hf 1 one_pos).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (coeff I (reduction f)), ?_⟩
  ext J
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · symm
    have hJ : ‖coeff J f‖ < 1 := by
      by_contra h'; push Not at h'
      exact h (by simp [S, h'])
    rw [coeff_reduction]
    by_contra hne
    have := (residue_ne_zero_iff _).1 hne
    rw [coeff_lowOrder f J hJ.le] at this
    exact absurd this hJ.ne

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField
