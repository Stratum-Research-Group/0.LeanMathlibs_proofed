import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedComposition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormMultiplicative
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

lemma restricted_bound {f : MvPowerSeries (Fin m) F} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : IsBounded f := IsRestricted.hasBoundedCoeffs hf

lemma supNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) F) {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : ∀ i ∈ s, IsBounded (f i)) (h : ∀ i ∈ s, supNorm (f i) ≤ θ) : supNorm (∑ i ∈ s, f i) ≤ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supNorm_zero, hθ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (supNorm_add_le (hb a (Finset.mem_insert_self a s))
      (hasBoundedCoeffs_sum s f fun i hi => hb i (Finset.mem_insert_of_mem hi))).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => hb i (Finset.mem_insert_of_mem hi)) (fun i hi => h i (Finset.mem_insert_of_mem hi))))

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) F)
    (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_zero : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (0 : MvPowerSeries (Fin m) F))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestricted_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma comp_smul (τ : Fin m → GlobalFrames.series m F) (a : F) (f : GlobalFrames.series m F) :
    GlobalFrames.comparison τ (a • f) = a • GlobalFrames.comparison τ f := by
  ext J
  rw [coeff_comp, map_smul, coeff_comp, smul_eq_mul, ← tsum_mul_left]
  congr 1; ext I; rw [map_smul, smul_eq_mul, mul_assoc]

lemma isRestricted_pow_mul (l : Fin m) {g : MvPowerSeries (Fin m) F} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (n : ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted ((X l : MvPowerSeries (Fin m) F) ^ n * g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [pow_succ', mul_assoc]; exact isRestricted_mul (isRestricted_X l) ih

lemma isRestricted_monomial (J : Fin m →₀ ℕ) (a : F) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPowerSeries.monomial J a : MvPowerSeries (Fin m) F) := by
  rw [← MvPolynomial.coe_monomial]; exact isRestricted_coe _

variable [CompleteSpace F]

lemma comp_sum {τ : Fin m → GlobalFrames.series m F} (hτ : ∀ l, IntegralityCondition (τ l)) {ι : Type*} (s : Finset ι)
    (f : ι → GlobalFrames.series m F) (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) :
    GlobalFrames.comparison τ (∑ i ∈ s, f i) = ∑ i ∈ s, GlobalFrames.comparison τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.comp_add hτ (h a (Finset.mem_insert_self a s))
        (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

variable {ι : Type} [Fintype ι]

def representative (τ : Fin m → GlobalFrames.series m F) (b : ι → GlobalFrames.series m F) (θ : ℝ) (g : GlobalFrames.series m F) : Prop :=
  ∃ c : ι → GlobalFrames.series m F, (∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c u) ∧ supNorm (c u) ≤ 1) ∧
    supNorm (g - ∑ u, GlobalFrames.comparison τ (c u) * b u) ≤ θ

variable {τ : Fin m → GlobalFrames.series m F} (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (τ l))
  {b : ι → GlobalFrames.series m F} (hb : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (b u))
include hτ hτR hb

lemma isRestricted_representative (c : ι → GlobalFrames.series m F) (hc : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c u)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ u, GlobalFrames.comparison τ (c u) * b u) :=
  isRestricted_sum _ _ fun u _ => isRestricted_mul (isRestricted_comp hτ hτR (hc u)) (hb u)

lemma representative_X {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, representative τ b θ (X l * b u)) {g : GlobalFrames.series m F}
    (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hr : representative τ b θ g) (l : Fin m) : representative τ b θ (X l * g) := by
  classical
  obtain ⟨c, hc, he⟩ := hr
  choose d hd he' using hstep l
  have hcd : ∀ u t, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c u * d u t) := fun u t => isRestricted_mul (hc u).1 (hd u t).1
  refine ⟨fun t => ∑ u, c u * d u t, fun t => ⟨isRestricted_sum _ _ fun u _ => hcd u t,
    supNorm_sum_le _ _ zero_le_one (fun u _ => restricted_bound (hcd u t)) fun u _ =>
      (supNorm_mul_le (restricted_bound (hc u).1) (restricted_bound (hd u t).1)).trans (by
        nlinarith [(hc u).2, (hd u t).2, supNorm_nonneg (c u), supNorm_nonneg (d u t)])⟩, ?_⟩
  set cc : ι → GlobalFrames.series m F := fun u => GlobalFrames.comparison τ (c u)
  set T : ι → GlobalFrames.series m F := fun u => ∑ t, GlobalFrames.comparison τ (d u t) * b t
  have h0 : ∀ t, GlobalFrames.comparison τ (∑ u, c u * d u t) = ∑ u, cc u * GlobalFrames.comparison τ (d u t) := fun t => by
    rw [comp_sum hτ _ _ fun u _ => hcd u t]
    exact Finset.sum_congr rfl fun u _ => comp_mul hτ (hc u).1 (hd u t).1
  have h1 : X l * ∑ u, cc u * b u = ∑ u, cc u * (X l * b u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ t, GlobalFrames.comparison τ (∑ u, c u * d u t) * b t = ∑ u, cc u * T u := by
    simp_rw [h0, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [T]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ u, cc u * (X l * b u - T u) = ∑ u, cc u * (X l * b u) - ∑ u, cc u * T u := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have key : X l * g - ∑ t, GlobalFrames.comparison τ (∑ u, c u * d u t) * b t =
      X l * (g - ∑ u, cc u * b u) + ∑ u, cc u * (X l * b u - T u) := by
    linear_combination h1 - h2 - h3
  rw [key]
  have hR1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (g - ∑ u, cc u * b u) := isRestricted_sub hg (isRestricted_representative hτ hτR hb c fun u => (hc u).1)
  have hR2 : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (X l * b u - T u) := fun u =>
    isRestricted_sub (isRestricted_mul (isRestricted_X l) (hb u)) (isRestricted_representative hτ hτR hb _ fun t => (hd u t).1)
  have hRestrictedComp : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (cc u) := fun u => isRestricted_comp hτ hτR (hc u).1
  refine (supNorm_add_le (restricted_bound (isRestricted_mul (isRestricted_X l) hR1))
    (restricted_bound (isRestricted_sum _ _ fun u _ => isRestricted_mul (hRestrictedComp u) (hR2 u)))).trans (max_le ?_ ?_)
  · rw [supNorm_mul (hasBoundedCoeffs_X l) (restricted_bound hR1), supNorm_X, one_mul]; exact he
  · refine supNorm_sum_le _ _ hθ (fun u _ => restricted_bound (isRestricted_mul (hRestrictedComp u) (hR2 u))) fun u _ => ?_
    refine (supNorm_mul_le (restricted_bound (hRestrictedComp u)) (restricted_bound (hR2 u))).trans ?_
    have a1 : supNorm (cc u) ≤ 1 := (Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.supNorm_comp_le hτ (restricted_bound (hc u).1)).trans (hc u).2
    have a2 : supNorm (X l * b u - T u) ≤ θ := he' u
    nlinarith [supNorm_nonneg (cc u), supNorm_nonneg (X l * b u - T u)]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField
