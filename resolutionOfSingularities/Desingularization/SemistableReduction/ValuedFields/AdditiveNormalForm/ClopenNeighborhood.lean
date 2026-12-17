import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TaylorExpansionData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

variable {p : ℕ} [hp : Fact p.Prime]

namespace TaylorExpansionData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TaylorExpansionData p E Kb Kc n)

def neighborhood : Set (Kb ⊗[Kc] Kb → ℝ) :=
  {x | ∀ a l I, x (numTerms Kc S.taylorCoeff S.maxTerm a l I) ≤ 1 ∧ x (numTermsBelow Kc S.taylorCoeff S.maxTerm a l I) ≤ 1}

theorem isUnit_det : IsUnit S.maxTerm.det :=
  isUnit_det_of_triangular S.maxTerm (fun a => by
      simp only [maxTerm, Matrix.map_apply]; exact (map_ne_zero S.T).mpr (S.F.diag a).2)
    (fun a l h => by simp only [maxTerm, Matrix.map_apply, S.F.tri a l h, map_zero])

theorem isClopen (hOm : differentialMultiplicity.{u} p) (hAmb : ambientAlgebraicClosure.{u}) :
    IsClopen ((↑) ⁻¹' S.neighborhood : Set (specPair Kc Kb Kb)) := by
  set B := S.coeffBound
  set L := Real.log B with hL
  have hB1 := S.one_le_bound
  have hL0 : 0 ≤ L := Real.log_nonneg hB1
  have ht₀ := S.ht₀
  have hCc : 0 ≤ S.constant := by unfold constant; have := S.hC₀; positivity
  set μ₁ := S.t₀ / (2 * (S.constant + 1)) with hμ₁d
  have hμ₁ : 0 < μ₁ := by positivity
  have hμC : S.constant * μ₁ ≤ S.t₀ / 2 := by
    rw [hμ₁d, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set q := 1 - S.t₀ / (2 * (L + S.t₀)) with hqd
  have hfr : S.t₀ / (2 * (L + S.t₀)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq0 : 0 < q := by linarith
  have hpos : 0 < S.t₀ / (2 * (L + S.t₀)) := by positivity
  have hq1 : q < 1 := by linarith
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
    ({x | x (numTerms Kc S.taylorCoeff S.maxTerm a l I) * Real.exp (-μ₁) ^ I.degree < Real.exp S.t₀} ∩
      {x | x (numTermsBelow Kc S.taylorCoeff S.maxTerm a l I) * Real.exp (-μ₁) ^ I.degree < Real.exp S.t₀})
  have hVo : IsOpen V :=
    isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun l => Sfin.isOpen_biInter fun I _ =>
      (isOpen_lt ((continuous_apply _).mul continuous_const) continuous_const).inter
        (isOpen_lt ((continuous_apply _).mul continuous_const) continuous_const)
  have hUc : IsClosed S.neighborhood := by
    have e : S.neighborhood = ⋂ a, ⋂ l, ⋂ I, ({x : Kb ⊗[Kc] Kb → ℝ | x (numTerms Kc S.taylorCoeff S.maxTerm a l I) ≤ 1} ∩
        {x | x (numTermsBelow Kc S.taylorCoeff S.maxTerm a l I) ≤ 1}) := by
      ext x; simp [neighborhood]
    rw [e]
    exact isClosed_iInter fun a => isClosed_iInter fun l => isClosed_iInter fun I =>
      (isClosed_le (continuous_apply _) continuous_const).inter
        (isClosed_le (continuous_apply _) continuous_const)
  have he1 : (1 : ℝ) < Real.exp S.t₀ := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr ht₀
  have heq : ∀ x ∈ specPair Kc Kb Kb, x ∈ S.neighborhood ↔ x ∈ V := by
    intro x hx
    constructor
    · intro hU
      simp only [V, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      intro a l I _
      have hr : Real.exp (-μ₁) ^ I.degree ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      exact ⟨lt_of_le_of_lt ((mul_le_of_le_one_right (TowerConnectedness.spectralNorm_nonneg hx _) hr).trans
          (hU a l I).1) he1,
        lt_of_le_of_lt ((mul_le_of_le_one_right (TowerConnectedness.spectralNorm_nonneg hx _) hr).trans
          (hU a l I).2) he1⟩
    · intro hV
      simp only [V, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hV
      refine S.norm_le_bound hOm hAmb x hx μ₁ q hμ₁ hμC hq0 hq1 hqB ?_
      intro a l I
      by_cases hI : I.degree ≤ N
      · exact ⟨(hV a l I hI).1.le, (hV a l I hI).2.le⟩
      · rw [not_le] at hI
        have hBx := norm_coord_le Kc S.taylorCoeff S.maxTerm S.htay hx a l I
        have hr0 : 0 ≤ Real.exp (-μ₁) ^ I.degree := by positivity
        exact ⟨((mul_le_mul_of_nonneg_right hBx.1 hr0).trans (far I hI)).trans he1.le,
          ((mul_le_mul_of_nonneg_right hBx.2 hr0).trans (far I hI)).trans he1.le⟩
  have hpre : ((↑) ⁻¹' S.neighborhood : Set (specPair Kc Kb Kb)) = (↑) ⁻¹' V := by
    ext ⟨x, hx⟩
    exact heq x hx
  exact ⟨hUc.preimage continuous_subtype_val, hpre ▸ hVo.preimage continuous_subtype_val⟩

end TaylorExpansionData

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
