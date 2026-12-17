import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SphericallyCompleteApproximation

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace BestApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {N : ℕ} (K' : Subfield M)

theorem exists_forall_norm_sub_sum_smul_le (hK : Desingularization.AbsorbingWords.SphericallyComplete K') : ∀ (t : ℕ) (v : Fin t → Fin N → M) (ξ : Fin N → M),
    ∃ c : Fin t → K', ∀ c' : Fin t → K',
      ‖ξ - ∑ i, (c i : M) • v i‖ ≤ ‖ξ - ∑ i, (c' i : M) • v i‖ := by
  intro t
  induction t with
  | zero => intro v ξ; exact ⟨Fin.elim0, fun c' => by simp⟩
  | succ t ih =>
    intro v ξ
    choose cst hcst using ih (fun i => v (Fin.castSucc i))
    obtain ⟨q, hqd⟩ : ∃ q : (Fin N → M) → ℝ,
        q = fun x => ‖x - ∑ i, (cst x i : M) • v (Fin.castSucc i)‖ := ⟨_, rfl⟩
    have hq : ∀ x, q x = ‖x - ∑ i, (cst x i : M) • v (Fin.castSucc i)‖ := fun x => by rw [hqd]
    have hq0 : ∀ x, 0 ≤ q x := fun x => by rw [hq]; exact norm_nonneg _
    have hsub : ∀ x y, q (x - y) ≤ max (q x) (q y) := by
      intro x y
      rw [hq, hq, hq]
      calc ‖(x - y) - ∑ i, (cst (x - y) i : M) • v (Fin.castSucc i)‖
          ≤ ‖(x - y) - ∑ i, ((cst x i - cst y i : K') : M) • v (Fin.castSucc i)‖ := hcst _ _
        _ = ‖(x - ∑ i, (cst x i : M) • v (Fin.castSucc i)) -
              (y - ∑ i, (cst y i : M) • v (Fin.castSucc i))‖ := by
            congr 1; simp only [Subfield.coe_sub, sub_smul, Finset.sum_sub_distrib]; abel
        _ ≤ _ := pi_norm_sub_le_max _ _
    have hsmul : ∀ (a : K') x, q ((a : M) • x) ≤ ‖(a : M)‖ * q x := by
      intro a x
      rw [hq, hq]
      calc ‖(a : M) • x - ∑ i, (cst ((a : M) • x) i : M) • v (Fin.castSucc i)‖
          ≤ ‖(a : M) • x - ∑ i, ((a * cst x i : K') : M) • v (Fin.castSucc i)‖ := hcst _ _
        _ = ‖(a : M) • (x - ∑ i, (cst x i : M) • v (Fin.castSucc i))‖ := by
            congr 1; simp only [Subfield.coe_mul, mul_smul, smul_sub, Finset.smul_sum]
        _ = _ := norm_smul _ _
    obtain ⟨c, hc⟩ := exists_forall_sub_smul_le_of_sphericallyComplete K' q hq0 hsub hsmul hK ξ (v (Fin.last t))
    refine ⟨Fin.snoc (α := fun _ => K') (cst (ξ - (c : M) • v (Fin.last t))) c, fun c' => ?_⟩
    calc ‖ξ - ∑ i, ((Fin.snoc (α := fun _ => K') (cst (ξ - (c : M) • v (Fin.last t))) c i : K') : M) • v i‖
        = q (ξ - (c : M) • v (Fin.last t)) := by
          rw [hq, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          congr 1; abel
      _ ≤ q (ξ - (c' (Fin.last t) : M) • v (Fin.last t)) := hc _
      _ ≤ ‖(ξ - (c' (Fin.last t) : M) • v (Fin.last t)) -
            ∑ i, (c' (Fin.castSucc i) : M) • v (Fin.castSucc i)‖ := by rw [hq]; exact hcst _ _
      _ = ‖ξ - ∑ i, (c' i : M) • v i‖ := by
          rw [Fin.sum_univ_castSucc]; congr 1; abel

end BestApproximation

theorem existsBestApproximation : ExistsBestApproximation.{u} := by
  intro M _ _ K' hK N t v ξ
  exact BestApproximation.exists_forall_norm_sub_sum_smul_le K' hK t v ξ

end Desingularization.SemistableReduction.AlgClosedValuedFields
