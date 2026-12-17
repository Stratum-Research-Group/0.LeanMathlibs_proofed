import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AdmissibleInterpolation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries Filter Topology
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

variable {p : ℕ} [hp : Fact p.Prime]

theorem limit_le {y q μ₁ Cc : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ)
    (h : ∀ k : ℕ, y * Real.exp (-(q ^ k * μ₁)) ^ d ≤ Real.exp (Cc * (q ^ k * μ₁))) : y ≤ 1 := by
  have ht : Tendsto (fun k : ℕ => q ^ k * μ₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const μ₁
  have h1 : Tendsto (fun k : ℕ => y * Real.exp (-(q ^ k * μ₁)) ^ d) atTop
      (𝓝 (y * Real.exp (-0) ^ d)) :=
    ((continuous_const.mul ((Real.continuous_exp.comp continuous_neg).pow d)).tendsto 0).comp ht
  have h2 : Tendsto (fun k : ℕ => Real.exp (Cc * (q ^ k * μ₁))) atTop (𝓝 (Real.exp (Cc * 0))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).comp ht
  have := le_of_tendsto_of_tendsto' h1 h2 h
  simpa using this

structure TaylorExpansionData (p : ℕ) (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField Kb] [IsUltrametricDist Kb] (Kc : Subfield Kb) (n : ℕ) where
  F : FramedDatum p E
  e : ℕ
  C₀ : ℝ
  t₀ : ℝ
  hC₀ : 0 < C₀
  ht₀ : 0 < t₀
  hW : LiesWithinBound F e C₀ t₀
  T : E →+* Kb
  hT : ∀ x, ‖T x‖ = ‖x‖
  isOrthogonalBasis : ∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc
  z : Fin n → Kb
  hz : IsOrthogonalBasis p z
  b : Fin e → Kb
  hf : IsOrthogonalBasis p (Sum.elim (fun s => T (F.u s)) b)
  taylorCoeff : Kb →+* MvPowerSeries (Fin n) Kb
  htay : ∀ x I, ‖coeff I (taylorCoeff x)‖ ≤ ‖x‖
  htay0 : ∀ x, constantCoeff (taylorCoeff x) = x
  htayz : ∀ s, taylorCoeff (z s) = C (z s) + X s
  hK : ∀ x ∈ Kc, ∀ I (Ω : Type u) [Field Ω] (ι₁ ι₂ : Kb →+* Ω), (∀ y ∈ Kc, ι₁ y = ι₂ y) →
      ι₁ (coeff I (taylorCoeff x)) = ι₂ (coeff I (taylorCoeff x))

namespace TaylorExpansionData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TaylorExpansionData p E Kb Kc n)

noncomputable def maxTerm : Matrix (Fin S.F.m) (Fin S.F.m) Kb := S.F.M.map S.T

noncomputable def coeffBound : ℝ := bound S.maxTerm * bound S.maxTerm⁻¹

theorem one_le_bound : 1 ≤ S.coeffBound := one_le_mul_of_one_le_of_one_le (Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound.one_le_bound _) (Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound.one_le_bound _)

noncomputable def constant : ℝ := S.C₀ * n * p

theorem norm_le_bound (hOm : differentialMultiplicity.{u} p) (hAmb : ambientAlgebraicClosure.{u}) (x : Kb ⊗[Kc] Kb → ℝ) (hx : x ∈ specPair Kc Kb Kb)
    (μ₁ q : ℝ) (hμ₁ : 0 < μ₁) (hμC : S.constant * μ₁ ≤ S.t₀ / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hqB : (1 - q) * Real.log S.coeffBound ≤ S.t₀ / 2) (hg : IsAdmissibleAt Kc S.taylorCoeff S.maxTerm x μ₁ (Real.exp S.t₀)) :
    ∀ a l I, x (numTerms Kc S.taylorCoeff S.maxTerm a l I) ≤ 1 ∧ x (numTermsBelow Kc S.taylorCoeff S.maxTerm a l I) ≤ 1 := by
  obtain ⟨Ω, iΩ, iU, iC, iA, ι₁, ι₂, h₁, h₂, h, hxt⟩ := exists_realization Kc hAmb x hx
  haveI : CharP Kb p := charP_of_injective_ringHom S.T.injective p
  haveI : CharP Ω p := charP_of_injective_ringHom ι₁.injective p
  have st : ∀ μ, 0 ≤ μ → IsAdmissibleAt Kc S.taylorCoeff S.maxTerm x μ (Real.exp S.t₀) →
      IsAdmissibleAt Kc S.taylorCoeff S.maxTerm x μ (Real.exp (S.constant * μ)) := by
    intro μ hμ hgx
    rw [admissible_iff Kc S.taylorCoeff S.maxTerm ι₁ ι₂ h x hxt] at hgx ⊢
    have := le_of_succ hOm S.F S.e S.C₀ S.t₀ S.hW S.T S.hT Kc S.isOrthogonalBasis n S.z S.hz S.b S.hf S.taylorCoeff S.htay
      S.htay0 S.htayz (fun y hy I j₁ j₂ hag => S.hK y hy I Ω j₁ j₂ hag) ι₁ ι₂ h₁ h₂ h μ hμ hgx
    have e : S.constant * μ = S.C₀ * (n * p * μ) := by unfold constant; ring
    rw [e]; exact this
  have hBx := fun a l I => norm_coord_le Kc S.taylorCoeff S.maxTerm S.htay hx a l I
  have hCc : 0 ≤ S.constant := by unfold constant; have := S.hC₀; positivity
  have it : ∀ k : ℕ, IsAdmissibleAt Kc S.taylorCoeff S.maxTerm x (q ^ k * μ₁) (Real.exp (S.constant * (q ^ k * μ₁))) := by
    intro k
    induction k with
    | zero => simpa using st μ₁ hμ₁.le hg
    | succ k ih =>
      apply st _ (by positivity)
      have hk : q * q ^ k ≤ 1 := by
        rw [← pow_succ']; exact pow_le_one₀ hq0.le hq1.le
      have bound : q * (S.constant * (q ^ k * μ₁)) + (1 - q) * Real.log S.coeffBound ≤ S.t₀ := by
        have : q * (S.constant * (q ^ k * μ₁)) ≤ S.constant * μ₁ := by
          have e : q * (S.constant * (q ^ k * μ₁)) = S.constant * μ₁ * (q * q ^ k) := by ring
          rw [e]; exact mul_le_of_le_one_right (by positivity) hk
        linarith
      have e : q ^ (k + 1) * μ₁ = q * (q ^ k * μ₁) := by ring
      intro a l I
      rw [e]
      exact ⟨(exists_interpolation (TowerConnectedness.spectralNorm_nonneg hx _) (hBx a l I).1 S.one_le_bound hq0.le hq1.le _
          (ih a l I).1).trans (Real.exp_le_exp.mpr bound),
        (exists_interpolation (TowerConnectedness.spectralNorm_nonneg hx _) (hBx a l I).2 S.one_le_bound hq0.le hq1.le _
          (ih a l I).2).trans (Real.exp_le_exp.mpr bound)⟩
  intro a l I
  exact ⟨limit_le hq0.le hq1 _ fun k => (it k a l I).1, limit_le hq0.le hq1 _ fun k => (it k a l I).2⟩

end TaylorExpansionData

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
