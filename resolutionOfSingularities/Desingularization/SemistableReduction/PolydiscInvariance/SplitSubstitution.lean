import Desingularization.SemistableReduction.PolydiscInvariance.BallPushData
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma algHom_div_eq_mul_inv {ι : Type} (Φ : K →ₐ[k] MvPowerSeries ι K) (a b : K) (hb : constantCoeff (Φ b) ≠ 0) (hb0 : b ≠ 0) :
    Φ (a / b) = Φ a * (Φ b)⁻¹ := by
  have e1 : Φ (a / b) * Φ b = Φ a := by rw [← map_mul, div_mul_cancel₀ a hb0]
  calc Φ (a / b) = Φ (a / b) * (Φ b * (Φ b)⁻¹) := by rw [MvPowerSeries.mul_inv_cancel _ hb, mul_one]
    _ = Φ a * (Φ b)⁻¹ := by rw [← mul_assoc, e1]

namespace BallPushData
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} {τ : SeriesAlgHom k K σ} {m e : ℕ} {q : Fin m → K} {v : Fin e → K} {B : SeriesAlgHom k K (Fin m ⊕ Fin e)}
  {A S : Subalgebra k K} {h : K} {r : ℝ} (P : BallPushData η τ q v B A S h r)
include P

noncomputable def splitSubst : (Fin m ⊕ Fin e) ⊕ (Fin m ⊕ Fin e) → MvPowerSeries (Fin m ⊕ Fin e) K :=
  Sum.elim (Sum.elim (fun _ => 0) (fun j => X (Sum.inr j))) (Sum.elim (fun a => X (Sum.inl a)) (fun _ => 0))

omit P in
lemma constantCoeff_splitSubst (i : (Fin m ⊕ Fin e) ⊕ (Fin m ⊕ Fin e)) : constantCoeff (splitSubst (K := K) i) = 0 := by
  rcases i with (a | j) | (a | j) <;> simp [splitSubst]

lemma isBoundedOnPolydisc_map_of_isGaussPointOfBall (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) {μ : ℝ} (hμ : 0 < μ) (hμh : μ ≤ η.v h) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K}
    (hp : IsGaussPointOfBall η B A μ η₁) (f : K) (hf : f ∈ S) :
    IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m => μ) (fun _ : Fin e => r)) (B f) (η₁.v f) := by
  have hBf : IsBoundedOnPolydisc η (fun _ => μ) (B f) (η₁.v f) := by
    rw [P.toFun_eq_gaussNorm_of_isGaussPointOfBall hWeightedBoundProperties hμ hμh hp f hf]; exact isBoundedOnPolydisc_gaussNorm (P.isBoundedOnPolydisc_map_of_mem_of_le_radius hWeightedBoundProperties hμ.le hμh f hf)
  have hBf' : IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m => μ) (fun _ : Fin e => (0 : ℝ))) (B f) (η₁.v f) :=
    hWeightedBoundProperties.mono hBf (fun i => by rcases i with a | j <;> simp [hμ.le]) le_rfl
  have hd := hWeightedBoundProperties.doubleSeries_of_preservesRadius (fun i => by rcases i with a | j <;> simp [hμ.le]) P.preservesPointAtRadius_ball hBf'
  have hρ' : ∀ i : Fin m ⊕ Fin e, 0 ≤ Sum.elim (fun _ : Fin m => μ) (fun _ : Fin e => r) i := fun i => by
    rcases i with a | j <;> simp [hμ.le, P.r0.le]
  have hρ : ∀ i : (Fin m ⊕ Fin e) ⊕ (Fin m ⊕ Fin e),
      0 ≤ Sum.elim (Sum.elim (fun _ : Fin m => (0 : ℝ)) fun _ : Fin e => r) (Sum.elim (fun _ : Fin m => μ) fun _ : Fin e => 0) i :=
    fun i => by rcases i with (a | j) | (a | j) <;> simp [hμ.le, P.r0.le]
  have hs := hWeightedBoundProperties.subst (c := splitSubst (K := K) (m := m) (e := e)) hρ hρ' hd (fun i => ⟨constantCoeff_splitSubst i, by
    rcases i with (a | j) | (a | j)
    · simpa [splitSubst] using isBoundedOnPolydisc_zero (w := η) (ρ := Sum.elim (fun _ : Fin m => μ) (fun _ : Fin e => r)) (le_refl (0 : ℝ))
    · simpa [splitSubst] using (hWeightedBoundProperties.const (w := η) hρ').2 (Sum.inr j)
    · simpa [splitSubst] using (hWeightedBoundProperties.const (w := η) hρ').2 (Sum.inl a)
    · simpa [splitSubst] using isBoundedOnPolydisc_zero (w := η) (ρ := Sum.elim (fun _ : Fin m => μ) (fun _ : Fin e => r)) (le_refl (0 : ℝ))⟩)
  have hc : HasSubst (splitSubst (K := K) (m := m) (e := e)) := hasSubst_of_constantCoeff_zero constantCoeff_splitSubst
  have key : subst (splitSubst (K := K) (m := m) (e := e)) (compExpand B B f) = B f := by
    rw [compExpand_eq_subst_groupLaw hA hB B (Sum.elim q v) (fun _ => false) P.ball f, subst_comp_subst_apply (hasSubst_groupLaw _) hc]
    have : (fun s => subst (splitSubst (K := K) (m := m) (e := e)) (groupLaw (K := K) (fun _ : Fin m ⊕ Fin e => false) s)) =
        (X : Fin m ⊕ Fin e → MvPowerSeries (Fin m ⊕ Fin e) K) := by
      funext s
      simp only [groupLaw, Bool.false_eq_true, if_false, add_zero]
      rw [subst_add hc, subst_X hc, subst_X hc]
      rcases s with a | j <;> simp [splitSubst]
    rw [this, subst_self]; rfl
  rwa [key] at hs

lemma isBoundedOnPolydisc_compExpand_of_isGaussPointOfBall (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) {μ : ℝ} (hμ : 0 < μ) (hμh : μ ≤ η.v h) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K}
    (hp : IsGaussPointOfBall η B A μ η₁) (f : K) (hf : f ∈ S) :
    IsBoundedOnPolydisc η (Sum.elim (fun _ : σ => (1 : ℝ)) (Sum.elim (fun _ : Fin m => μ) (fun _ : Fin e => r))) (compExpand τ B f) (η₁.v f) :=
  hWeightedBoundProperties.doubleSeries_of_preservesRadius (fun i => by rcases i with a | j <;> simp [hμ.le, P.r0.le]) P.fixτ (P.isBoundedOnPolydisc_map_of_isGaussPointOfBall hWeightedBoundProperties hA hB hμ hμh hp f hf)

end BallPushData
end Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
