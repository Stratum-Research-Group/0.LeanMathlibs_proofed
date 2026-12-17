import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation
import Desingularization.CompleteValuedFields.SupNormMul
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries (Fin m) F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := IsRestricted.hasBoundedCoeffs hf

lemma supNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) F) {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.supNorm (f i) ≤ θ) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ i ∈ s, f i) ≤ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hθ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hb a (Finset.mem_insert_self a s))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum s f fun i hi => hb i (Finset.mem_insert_of_mem hi))).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => hb i (Finset.mem_insert_of_mem hi)) (fun i hi => h i (Finset.mem_insert_of_mem hi))))

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) F)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries (Fin m) F))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestricted_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma comp_smul (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (a : F) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (a • f) = a • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f := by
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, map_smul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, smul_eq_mul, ← tsum_mul_left]
  congr 1; ext I; rw [map_smul, smul_eq_mul, mul_assoc]

lemma isRestricted_X_pow_mul (l : Fin m) {g : MvPowerSeries (Fin m) F} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted ((X l : MvPowerSeries (Fin m) F) ^ n * g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [pow_succ', mul_assoc]; exact isRestricted_mul (isRestricted_X l) ih

lemma isRestricted_monomial (J : Fin m →₀ ℕ) (a : F) : Desingularization.NonarchimedeanAnalysis.IsRestricted (monomial J a : MvPowerSeries (Fin m) F) := by
  rw [← MvPolynomial.coe_monomial]; exact isRestricted_coe _

variable [CompleteSpace F]

lemma comp_sum {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {ι : Type*} (s : Finset ι)
    (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_add hτ (h a (Finset.mem_insert_self a s))
        (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

variable {ι : Type} [Fintype ι]

def IsApproxRepresented (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (θ : ℝ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : Prop :=
  ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, (∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c u) ≤ 1) ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (g - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u) ≤ θ

variable {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u))
include hτ hτR hb

lemma isRestricted_sum_comp_mul (c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (hc : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u) :=
  isRestricted_sum _ _ fun u _ => isRestricted_mul (isRestricted_comp hτ hτR (hc u)) (hb u)

lemma isApproxRepresented_X_mul {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, IsApproxRepresented τ b θ (X l * b u)) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F}
    (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hr : IsApproxRepresented τ b θ g) (l : Fin m) : IsApproxRepresented τ b θ (X l * g) := by
  classical
  obtain ⟨c, hc, he⟩ := hr
  choose d hd he' using hstep l
  have hcd : ∀ u t, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u * d u t) := fun u t => isRestricted_mul (hc u).1 (hd u t).1
  refine ⟨fun t => ∑ u, c u * d u t, fun t => ⟨isRestricted_sum _ _ fun u _ => hcd u t,
    supNorm_sum_le _ _ zero_le_one (fun u _ => hasBoundedCoeffs_of_isRestricted (hcd u t)) fun u _ =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_isRestricted (hc u).1) (hasBoundedCoeffs_of_isRestricted (hd u t).1)).trans (by
        nlinarith [(hc u).2, (hd u t).2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (c u), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (d u t)])⟩, ?_⟩
  set cc : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun u => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u)
  set T : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun u => ∑ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d u t) * b t
  have h0 : ∀ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ u, c u * d u t) = ∑ u, cc u * Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d u t) := fun t => by
    rw [comp_sum hτ _ _ fun u _ => hcd u t]
    exact Finset.sum_congr rfl fun u _ => comp_mul hτ (hc u).1 (hd u t).1
  have h1 : X l * ∑ u, cc u * b u = ∑ u, cc u * (X l * b u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ u, c u * d u t) * b t = ∑ u, cc u * T u := by
    simp_rw [h0, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [T]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ u, cc u * (X l * b u - T u) = ∑ u, cc u * (X l * b u) - ∑ u, cc u * T u := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have key : X l * g - ∑ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ u, c u * d u t) * b t =
      X l * (g - ∑ u, cc u * b u) + ∑ u, cc u * (X l * b u - T u) := by
    linear_combination h1 - h2 - h3
  rw [key]
  have hR1 : Desingularization.NonarchimedeanAnalysis.IsRestricted (g - ∑ u, cc u * b u) := isRestricted_sub hg (isRestricted_sum_comp_mul hτ hτR hb c fun u => (hc u).1)
  have hR2 : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (X l * b u - T u) := fun u =>
    isRestricted_sub (isRestricted_mul (isRestricted_X l) (hb u)) (isRestricted_sum_comp_mul hτ hτR hb _ fun t => (hd u t).1)
  have hCoeffRestricted : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (cc u) := fun u => isRestricted_comp hτ hτR (hc u).1
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_of_isRestricted (isRestricted_mul (isRestricted_X l) hR1))
    (hasBoundedCoeffs_of_isRestricted (isRestricted_sum _ _ fun u _ => isRestricted_mul (hCoeffRestricted u) (hR2 u)))).trans (max_le ?_ ?_)
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l) (hasBoundedCoeffs_of_isRestricted hR1), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X, one_mul]; exact he
  · refine supNorm_sum_le _ _ hθ (fun u _ => hasBoundedCoeffs_of_isRestricted (isRestricted_mul (hCoeffRestricted u) (hR2 u))) fun u _ => ?_
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_isRestricted (hCoeffRestricted u)) (hasBoundedCoeffs_of_isRestricted (hR2 u))).trans ?_
    have a1 : Desingularization.NonarchimedeanAnalysis.supNorm (cc u) ≤ 1 := (Desingularization.LogResolution.FiberSystems.TranslationComposition.supNorm_comp_le hτ (hasBoundedCoeffs_of_isRestricted (hc u).1)).trans (hc u).2
    have a2 : Desingularization.NonarchimedeanAnalysis.supNorm (X l * b u - T u) ≤ θ := he' u
    nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (cc u), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (X l * b u - T u)]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation
