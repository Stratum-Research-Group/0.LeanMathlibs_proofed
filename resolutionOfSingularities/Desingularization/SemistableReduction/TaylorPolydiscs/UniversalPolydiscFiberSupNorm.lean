import Desingularization.SemistableReduction.TaylorPolydiscs.IteratedRootComponents
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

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

theorem coeffNormLe_subst {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, CoeffsNormLeOne (τ l))
    (h0 : ∀ l, constantCoeff (τ l) = 0) {f : MvPowerSeries (Fin m) Q} {C : ℝ} (hC : 0 ≤ C)
    (hf : CoeffNormLe C f) : CoeffNormLe C (subst τ f) := by
  intro e
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h0)]
  refine norm_finsum_le _ hC fun d => ?_
  rw [smul_eq_mul, norm_mul]
  have hd : CoeffNormLe 1 (d.prod fun s e => τ s ^ e) := by
    unfold Finsupp.prod
    exact coeffNormLe_prod _ _ fun s _ => CoeffNormLe.pow (hτ s) _
  calc _ ≤ C * 1 := mul_le_mul (hf d) (hd e) (norm_nonneg _) hC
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

lemma hasBoundedCoeffs_sum_smul {B : IntermediateField k L} {η : L →ₐ[k] Q} {Φ : L →ₐ[k] MvPowerSeries (Fin m) Q}
    (hc : IsContractivePolydiscMap B η Φ) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Φ (h s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hc.contr (h s)⟩

theorem supNorm_sum_smul_le_of_isUniversalPolydiscFiber {B : IntermediateField k L} {y : Fin m → L} {η₁ : L →ₐ[k] Q}
    {Φ₁ Φ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q} (h1 : IsUniversalPolydiscFiber B y η₁ Φ₁) (h2 : IsContractivePolydiscMap B η₁ Φ₂)
    {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₂ (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₁ (h s)) := by
  obtain ⟨τ, hτ, hΦ⟩ := h1.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Φ₂
    (by simpa using h2)
  have heq : ∑ s, c s • Φ₂ (h s) = subst τ (∑ s, c s • Φ₁ (h s)) := by
    rw [subst_sum_smul (fun l => (hτ l).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hΦ (h s)]
    congr 2
  rw [heq]
  have hb := hasBoundedCoeffs_sum_smul h1.ctr c h
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (coeffNormLe_subst (fun l => (hτ l).1) (fun l => (hτ l).2)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb))

theorem supNorm_sum_smul_eq_of_isUniversalPolydiscFiber {B : IntermediateField k L} {y : Fin m → L} {η₁ : L →ₐ[k] Q}
    {Φ₁ Φ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q} (h1 : IsUniversalPolydiscFiber B y η₁ Φ₁) (h2 : IsUniversalPolydiscFiber B y η₁ Φ₂)
    {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₂ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₁ (h s)) :=
  le_antisymm (supNorm_sum_smul_le_of_isUniversalPolydiscFiber h1 h2.ctr c h) (supNorm_sum_smul_le_of_isUniversalPolydiscFiber h2 h1.ctr c h)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
