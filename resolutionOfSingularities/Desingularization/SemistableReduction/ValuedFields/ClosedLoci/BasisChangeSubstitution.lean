import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FrobeniusContent
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullDensity

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

lemma norm_finsum_le {ι : Type*} (g : ι → Q) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖g i‖ ≤ C) :
    ‖∑ᶠ i, g i‖ ≤ C := by
  classical
  by_cases hf : (Function.support g).Finite
  · rw [finsum_eq_sum g hf]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i
  · rw [finsum_of_infinite_support hf, norm_zero]
    exact hC

theorem basisChange_subst {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, IntegralityCondition (τ l))
    (h0 : ∀ l, constantCoeff (τ l) = 0) {f : MvPowerSeries (Fin m) Q} {C : ℝ} (hC : 0 ≤ C)
    (hf : changeOfBasis C f) : changeOfBasis C (subst τ f) := by
  intro e
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h0)]
  refine norm_finsum_le _ hC fun d => ?_
  rw [smul_eq_mul, norm_mul]
  have hp : changeOfBasis 1 (d.prod fun s e => τ s ^ e) := by
    unfold Finsupp.prod
    exact coeffBounded_prod _ _ fun s _ => changeOfBasis.pow (hτ s) _
  calc _ ≤ C * 1 := mul_le_mul (hf d) (hp e) (norm_nonneg _) hC
    _ = C := mul_one C

theorem subst_sum_smul {τ : Fin m → MvPowerSeries (Fin m) Q} (h0 : ∀ l, constantCoeff (τ l) = 0)
    {r : ℕ} (c : Fin r → Q) (f : Fin r → MvPowerSeries (Fin m) Q) :
    subst τ (∑ s, c s • f s) = ∑ s, c s • subst τ (f s) := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_sum]
  simp only [map_smul]

end

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {m : ℕ}

lemma isBounded_linearCombination {B : IntermediateField k L} {η : L →ₐ[k] Q} {Φ : L →ₐ[k] MvPowerSeries (Fin m) Q}
    (hc : IsContraction B η Φ) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    IsBounded (∑ s, c s • Φ (h s)) :=
  hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ ⟨_, hc.contr (h s)⟩

theorem supNorm_le_of_fiber {B : IntermediateField k L} {y : Fin m → L} {η₁ : L →ₐ[k] Q}
    {Φ₁ Φ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q} (h1 : IsFibration B y η₁ Φ₁) (h2 : IsContraction B η₁ Φ₂)
    {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    supNorm (∑ s, c s • Φ₂ (h s)) ≤ supNorm (∑ s, c s • Φ₁ (h s)) := by
  obtain ⟨τ, hτ, hΦ⟩ := h1.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Φ₂
    (by simpa using h2)
  have heq : ∑ s, c s • Φ₂ (h s) = subst τ (∑ s, c s • Φ₁ (h s)) := by
    rw [subst_sum_smul (fun l => (hτ l).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hΦ (h s)]
    congr 2
  rw [heq]
  have hb := isBounded_linearCombination h1.ctr c h
  exact supNorm_le (supNorm_nonneg _) (basisChange_subst (fun l => (hτ l).1) (fun l => (hτ l).2)
    (supNorm_nonneg _) (norm_coeff_le_supNorm hb))

theorem supNorm_eq_of_fiber {B : IntermediateField k L} {y : Fin m → L} {η₁ : L →ₐ[k] Q}
    {Φ₁ Φ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q} (h1 : IsFibration B y η₁ Φ₁) (h2 : IsFibration B y η₁ Φ₂)
    {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    supNorm (∑ s, c s • Φ₂ (h s)) = supNorm (∑ s, c s • Φ₁ (h s)) :=
  le_antisymm (supNorm_le_of_fiber h1 h2.ctr c h) (supNorm_le_of_fiber h2 h1.ctr c h)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullDensity
