import Desingularization.LogResolution.OrthonormalPBasis.WeightedTensorCoeffBound
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries Filter Topology
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

variable {p : ℕ} [hp : Fact p.Prime]

theorem le_one_of_forall_mul_exp_pow_le_exp {y q μ₁ Cc : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ)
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

structure TaylorWindowData (p : ℕ) (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField Kb] [IsUltrametricDist Kb] (Kc : Subfield Kb) (n : ℕ) where
  F : PerfectPBasisTriangularFrame p E
  e : ℕ
  C₀ : ℝ
  t₀ : ℝ
  hC₀ : 0 < C₀
  ht₀ : 0 < t₀
  hW : WindowEstimate F e C₀ t₀
  T : E →+* Kb
  hT : ∀ x, ‖T x‖ = ‖x‖
  embedding_mem_of_mem : ∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc
  z : Fin n → Kb
  hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z
  b : Fin e → Kb
  hf : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => T (F.u s)) b)
  taylor : Kb →+* MvPowerSeries (Fin n) Kb
  htay : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
  htay0 : ∀ x, constantCoeff (taylor x) = x
  htayz : ∀ s, taylor (z s) = C (z s) + X s
  hK : ∀ x ∈ Kc, ∀ I (Ω : Type u) [Field Ω] (ι₁ ι₂ : Kb →+* Ω), (∀ y ∈ Kc, ι₁ y = ι₂ y) →
      ι₁ (coeff I (taylor x)) = ι₂ (coeff I (taylor x))

namespace TaylorWindowData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TaylorWindowData p E Kb Kc n)

noncomputable def frameMatrix : Matrix (Fin S.F.m) (Fin S.F.m) Kb := S.F.M.map S.T

noncomputable def entryBound : ℝ := entryNormBound S.frameMatrix * entryNormBound S.frameMatrix⁻¹

theorem one_le_entryBound : 1 ≤ S.entryBound := one_le_mul_of_one_le_of_one_le (one_le_entryNormBound _) (one_le_entryNormBound _)

noncomputable def scaledWindowConst : ℝ := S.C₀ * n * p

theorem tensorEntryCoeff_le_one_of_weightedTensorCoeffBounded (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (x : Kb ⊗[Kc] Kb → ℝ) (hx : x ∈ tensorSpectrum Kc Kb Kb)
    (μ₁ q : ℝ) (hμ₁ : 0 < μ₁) (hμC : S.scaledWindowConst * μ₁ ≤ S.t₀ / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hqB : (1 - q) * Real.log S.entryBound ≤ S.t₀ / 2) (hg : WeightedTensorCoeffBounded Kc S.taylor S.frameMatrix x μ₁ (Real.exp S.t₀)) :
    ∀ a l I, x (tensorEntryCoeff Kc S.taylor S.frameMatrix a l I) ≤ 1 ∧ x (tensorEntryCoeffSwap Kc S.taylor S.frameMatrix a l I) ≤ 1 := by
  obtain ⟨Ω, iΩ, iU, iC, iA, ι₁, ι₂, h₁, h₂, h, hxt⟩ := exists_isometric_embeddings_of_mem_tensorSpectrum Kc hAmb x hx
  haveI : CharP Kb p := charP_of_injective_ringHom S.T.injective p
  haveI : CharP Ω p := charP_of_injective_ringHom ι₁.injective p
  have st : ∀ μ, 0 ≤ μ → WeightedTensorCoeffBounded Kc S.taylor S.frameMatrix x μ (Real.exp S.t₀) →
      WeightedTensorCoeffBounded Kc S.taylor S.frameMatrix x μ (Real.exp (S.scaledWindowConst * μ)) := by
    intro μ hμ hgx
    rw [weightedTensorCoeffBounded_iff Kc S.taylor S.frameMatrix ι₁ ι₂ h x hxt] at hgx ⊢
    have := weightedCoeffBounded_of_windowEstimate hOm S.F S.e S.C₀ S.t₀ S.hW S.T S.hT Kc S.embedding_mem_of_mem n S.z S.hz S.b S.hf S.taylor S.htay
      S.htay0 S.htayz (fun y hy I j₁ j₂ hag => S.hK y hy I Ω j₁ j₂ hag) ι₁ ι₂ h₁ h₂ h μ hμ hgx
    have e : S.scaledWindowConst * μ = S.C₀ * (n * p * μ) := by unfold scaledWindowConst; ring
    rw [e]; exact this
  have hBx := fun a l I => tensorEntryCoeff_le_entryNormBound_mul Kc S.taylor S.frameMatrix S.htay hx a l I
  have hCc : 0 ≤ S.scaledWindowConst := by unfold scaledWindowConst; have := S.hC₀; positivity
  have it : ∀ k : ℕ, WeightedTensorCoeffBounded Kc S.taylor S.frameMatrix x (q ^ k * μ₁) (Real.exp (S.scaledWindowConst * (q ^ k * μ₁))) := by
    intro k
    induction k with
    | zero => simpa using st μ₁ hμ₁.le hg
    | succ k ih =>
      apply st _ (by positivity)
      have hk : q * q ^ k ≤ 1 := by
        rw [← pow_succ']; exact pow_le_one₀ hq0.le hq1.le
      have bound : q * (S.scaledWindowConst * (q ^ k * μ₁)) + (1 - q) * Real.log S.entryBound ≤ S.t₀ := by
        have : q * (S.scaledWindowConst * (q ^ k * μ₁)) ≤ S.scaledWindowConst * μ₁ := by
          have e : q * (S.scaledWindowConst * (q ^ k * μ₁)) = S.scaledWindowConst * μ₁ * (q * q ^ k) := by ring
          rw [e]; exact mul_le_of_le_one_right (by positivity) hk
        linarith
      have e : q ^ (k + 1) * μ₁ = q * (q ^ k * μ₁) := by ring
      intro a l I
      rw [e]
      exact ⟨(mul_exp_pow_le_interpolate (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (hBx a l I).1 S.one_le_entryBound hq0.le hq1.le _
          (ih a l I).1).trans (Real.exp_le_exp.mpr bound),
        (mul_exp_pow_le_interpolate (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (hBx a l I).2 S.one_le_entryBound hq0.le hq1.le _
          (ih a l I).2).trans (Real.exp_le_exp.mpr bound)⟩
  intro a l I
  exact ⟨le_one_of_forall_mul_exp_pow_le_exp hq0.le hq1 _ fun k => (it k a l I).1, le_one_of_forall_mul_exp_pow_le_exp hq0.le hq1 _ fun k => (it k a l I).2⟩

end TaylorWindowData

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor
