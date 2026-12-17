import Desingularization.SemistableReduction.AdditivePolynomials.TensorWindowData
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TensorTransitionMatrix

variable {p : ℕ} [hp : Fact p.Prime]

namespace TensorWindowData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TensorWindowData p E Kb Kc n)

def unitRegion : Set (Kb ⊗[Kc] Kb → ℝ) :=
  {x | ∀ a l I, x (tensorTransitionCoeff Kc S.taylor S.mappedMatrix a l I) ≤ 1 ∧ x (tensorTransitionCoeffSwap Kc S.taylor S.mappedMatrix a l I) ≤ 1}

theorem isUnit_det_mappedMatrix : IsUnit S.mappedMatrix.det :=
  isUnit_det_of_lowerTriangular S.mappedMatrix (fun a => by
      simp only [mappedMatrix, Matrix.map_apply]; exact (map_ne_zero S.T).mpr (S.F.diag a).2)
    (fun a l h => by simp only [mappedMatrix, Matrix.map_apply, S.F.tri a l h, map_zero])

theorem isClopen_unitRegion (hOm : ExistsWeightedGaussCompletion.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) :
    IsClopen ((↑) ⁻¹' S.unitRegion : Set (tensorSpectrum Kc Kb Kb)) := by
  set B := S.entryBound
  set L := Real.log B with hL
  have hB1 := S.one_le_entryBound
  have hL0 : 0 ≤ L := Real.log_nonneg hB1
  have ht₀ := S.ht₀
  have hCc : 0 ≤ S.scaledWindowConstant := by unfold scaledWindowConstant; have := S.hC₀; positivity
  set μ₁ := S.t₀ / (2 * (S.scaledWindowConstant + 1)) with hμ₁d
  have hμ₁ : 0 < μ₁ := by positivity
  have hμC : S.scaledWindowConstant * μ₁ ≤ S.t₀ / 2 := by
    rw [hμ₁d, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set q := 1 - S.t₀ / (2 * (L + S.t₀)) with hqd
  have hfr : S.t₀ / (2 * (L + S.t₀)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by
    have : 0 < S.t₀ / (2 * (L + S.t₀)) := by positivity
    linarith
  have hqB : (1 - q) * L ≤ S.t₀ / 2 := by
    rw [hqd, sub_sub_cancel, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set N := ⌈L / μ₁⌉₊ with hN
  have far : ∀ I : Fin n →₀ ℕ, N < I.degree → B * Real.exp (-μ₁) ^ I.degree ≤ 1 := by
    intro I hI
    have h1 : Real.exp (-μ₁) ^ I.degree ≤ Real.exp (-μ₁) ^ N :=
      pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hI.le
    have h2 : Real.exp (-μ₁) ^ N ≤ B⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_log (by linarith : (0:ℝ) < B), ← Real.exp_neg,
        Real.exp_le_exp, ← hL]
      have : L / μ₁ ≤ N := Nat.le_ceil _
      rw [div_le_iff₀ hμ₁] at this
      nlinarith
    calc B * Real.exp (-μ₁) ^ I.degree ≤ B * B⁻¹ :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have Sfin := Finsupp.finite_of_degree_le (σ := Fin n) N
  let V : Set (Kb ⊗[Kc] Kb → ℝ) := ⋂ a, ⋂ l, ⋂ I ∈ {I : Fin n →₀ ℕ | I.degree ≤ N},
    ({x | x (tensorTransitionCoeff Kc S.taylor S.mappedMatrix a l I) * Real.exp (-μ₁) ^ I.degree < Real.exp S.t₀} ∩
      {x | x (tensorTransitionCoeffSwap Kc S.taylor S.mappedMatrix a l I) * Real.exp (-μ₁) ^ I.degree < Real.exp S.t₀})
  have hVo : IsOpen V :=
    isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun l => Sfin.isOpen_biInter fun I _ =>
      (isOpen_lt ((continuous_apply _).mul continuous_const) continuous_const).inter
        (isOpen_lt ((continuous_apply _).mul continuous_const) continuous_const)
  have hUc : IsClosed S.unitRegion := by
    have e : S.unitRegion = ⋂ a, ⋂ l, ⋂ I, ({x : Kb ⊗[Kc] Kb → ℝ | x (tensorTransitionCoeff Kc S.taylor S.mappedMatrix a l I) ≤ 1} ∩
        {x | x (tensorTransitionCoeffSwap Kc S.taylor S.mappedMatrix a l I) ≤ 1}) := by
      ext x; simp [unitRegion]
    rw [e]
    exact isClosed_iInter fun a => isClosed_iInter fun l => isClosed_iInter fun I =>
      (isClosed_le (continuous_apply _) continuous_const).inter
        (isClosed_le (continuous_apply _) continuous_const)
  have he1 : (1 : ℝ) < Real.exp S.t₀ := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr ht₀
  have heq : ∀ x ∈ tensorSpectrum Kc Kb Kb, x ∈ S.unitRegion ↔ x ∈ V := by
    intro x hx
    constructor
    · intro hU
      simp only [V, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      intro a l I _
      have hr : Real.exp (-μ₁) ^ I.degree ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      exact ⟨lt_of_le_of_lt ((mul_le_of_le_one_right (ConnectedSpectrumTower.apply_nonneg_of_mem_tensorSpectrum hx _) hr).trans (hU a l I).1) he1,
        lt_of_le_of_lt ((mul_le_of_le_one_right (ConnectedSpectrumTower.apply_nonneg_of_mem_tensorSpectrum hx _) hr).trans (hU a l I).2) he1⟩
    · intro hV
      simp only [V, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hV
      refine S.apply_tensorTransitionCoeff_le_one hOm hAmb x hx μ₁ q hμ₁ hμC hq0 hq1 hqB ?_
      intro a l I
      by_cases hI : I.degree ≤ N
      · exact ⟨(hV a l I hI).1.le, (hV a l I hI).2.le⟩
      · rw [not_le] at hI
        have hBx := apply_tensorTransitionCoeff_le_entryNormBound_mul Kc S.taylor S.mappedMatrix S.htay hx a l I
        have hr0 : 0 ≤ Real.exp (-μ₁) ^ I.degree := by positivity
        exact ⟨((mul_le_mul_of_nonneg_right hBx.1 hr0).trans (far I hI)).trans he1.le,
          ((mul_le_mul_of_nonneg_right hBx.2 hr0).trans (far I hI)).trans he1.le⟩
  have hpre : ((↑) ⁻¹' S.unitRegion : Set (tensorSpectrum Kc Kb Kb)) = (↑) ⁻¹' V := by
    ext ⟨x, hx⟩
    exact heq x hx
  exact ⟨hUc.preimage continuous_subtype_val, hpre ▸ hVo.preimage continuous_subtype_val⟩

end TensorWindowData

end Desingularization.SemistableReduction.AdditivePolynomials.TensorTransitionMatrix
