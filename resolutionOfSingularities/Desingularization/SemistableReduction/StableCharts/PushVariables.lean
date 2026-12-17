import Desingularization.SemistableReduction.StableCharts.NormNearOne
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}

theorem isGaussTuple_pushVariables (D : PushedEmbeddingData X L) : IsGaussTuple (normValuation Ω) K.val D.Y.s' (fun _ => 1) := by
  have hinj : Function.Injective (fun i : Fin X.e => Fin.natAdd 1 (Fin.castAdd X.e i)) :=
    fun i j h => Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h)
  have h1 := isGaussTuple_comp_injective D.hgauss hinj
  have e1 : (Fin.append ![D.Y.u] (Fin.append D.Y.s' D.Y.c) ∘ fun i : Fin X.e => Fin.natAdd 1 (Fin.castAdd X.e i)) =
      D.Y.s' := by funext i; simp
  have e2 : (Fin.append ![D.Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0) ∘ fun i : Fin X.e => Fin.natAdd 1 (Fin.castAdd X.e i)) =
      fun _ => 1 := by funext i; simp
  rw [e1, e2] at h1
  exact isGaussTuple_of_le (base_le D) h1

theorem norm_pushVariables (D : PushedEmbeddingData X L) (i : Fin X.e) : ‖D.Y.s' i‖ = 1 := by
  have := (norm_eq_and_norm_coeff_le_of_isGaussTuple (isGaussTuple_pushVariables D)).1 i; simpa using this

theorem eq_of_norm_mul_radius_pow_eq (D : PushedEmbeddingData X L) {c₁ c₂ : Ω} (h₁ : c₁ ∈ closure (K : Set Ω)) (h₂ : c₂ ∈ closure (K : Set Ω))
    (h₁0 : c₁ ≠ 0) (h₂0 : c₂ ≠ 0) {n₁ n₂ : ℕ}
    (heq : ‖c₁‖ * (radius D : ℝ) ^ n₁ = ‖c₂‖ * (radius D : ℝ) ^ n₂) : n₁ = n₂ := by
  obtain ⟨g₁, hg₁K, hg₁⟩ := exists_norm_eq_of_mem_closure h₁ h₁0
  obtain ⟨g₂, hg₂K, hg₂⟩ := exists_norm_eq_of_mem_closure h₂ h₂0
  have hν0 : ((X.ν₄ : K) : Ω) ≠ 0 := fourthNormalizer_ne_zero X
  have hru : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have hrad : (radius D : ℝ) = ‖((X.ν₄ : K) : Ω)‖ / D.Y.ru := by
    simp only [radius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm]; ring
  rw [hrad, div_pow, div_pow] at heq
  have hA : 0 < ‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₁ := mul_pos (norm_pos_iff.2 h₁0) (pow_pos (norm_pos_iff.2 hν0) _)
  have hB : 0 < ‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₂ := mul_pos (norm_pos_iff.2 h₂0) (pow_pos (norm_pos_iff.2 hν0) _)
  have key : ‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₁ * (D.Y.ru : ℝ) ^ n₂ =
      ‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₂ * (D.Y.ru : ℝ) ^ n₁ := by
    field_simp at heq; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨j, rfl⟩ : ∃ j, n₂ = n₁ + (j + 1) := ⟨n₂ - n₁ - 1, by omega⟩
    apply point_parameterNorm_pow_ne_norm D (Nat.succ_pos j) (div_mem (mul_mem hg₂K (pow_mem (X.ν₄ : K).2 (n₁ + (j + 1))))
      (mul_mem hg₁K (pow_mem (X.ν₄ : K).2 n₁)))
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hg₁, hg₂, eq_div_iff hA.ne']
    have hp : (D.Y.ru : ℝ) ^ n₁ ≠ 0 := (pow_pos hru _).ne'
    have k2 : (‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₁ * (D.Y.ru : ℝ) ^ (j + 1)) * (D.Y.ru : ℝ) ^ n₁ =
        (‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ (n₁ + (j + 1))) * (D.Y.ru : ℝ) ^ n₁ := by
      rw [← key, pow_add]; ring
    have k3 := mul_right_cancel₀ hp k2
    rw [← k3, Nat.succ_eq_add_one]; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n₁ = n₂ + (j + 1) := ⟨n₁ - n₂ - 1, by omega⟩
    apply point_parameterNorm_pow_ne_norm D (Nat.succ_pos j) (div_mem (mul_mem hg₁K (pow_mem (X.ν₄ : K).2 (n₂ + (j + 1))))
      (mul_mem hg₂K (pow_mem (X.ν₄ : K).2 n₂)))
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hg₁, hg₂, eq_div_iff hB.ne']
    have hp : (D.Y.ru : ℝ) ^ n₂ ≠ 0 := (pow_pos hru _).ne'
    have k2 : (‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₂ * (D.Y.ru : ℝ) ^ (j + 1)) * (D.Y.ru : ℝ) ^ n₂ =
        (‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ (n₂ + (j + 1))) * (D.Y.ru : ℝ) ^ n₂ := by
      rw [key, pow_add]; ring
    have k3 := mul_right_cancel₀ hp k2
    rw [← k3, Nat.succ_eq_add_one]; ring

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
