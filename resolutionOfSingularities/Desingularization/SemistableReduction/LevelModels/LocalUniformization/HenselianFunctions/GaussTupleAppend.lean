import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]

section
variable {n m : ℕ}

noncomputable def leftExponent (D : Fin (n + m) →₀ ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => D (Fin.castAdd m i)
noncomputable def rightExponent (D : Fin (n + m) →₀ ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => D (Fin.natAdd n j)

theorem appendExponent_leftExponent_rightExponent (D : Fin (n + m) →₀ ℕ) : appendExponent (leftExponent D) (rightExponent D) = D := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [appendExponent_castAdd]; rfl
  · rw [appendExponent_natAdd]; rfl

theorem eq_of_leftExponent_eq_of_rightExponent_eq {D D' : Fin (n + m) →₀ ℕ} (h1 : leftExponent D = leftExponent D') (h2 : rightExponent D = rightExponent D') : D = D' := by
  rw [← appendExponent_leftExponent_rightExponent D, ← appendExponent_leftExponent_rightExponent D', h1, h2]
end

theorem isGaussTuple_append {L : IntermediateField k F} {n m : ℕ} {x : Fin n → F} {y : Fin m → F}
    {ρ : Fin n → ℝ≥0} {σ : Fin m → ℝ≥0} (hx : IsGaussTuple (normValuation F) L.val x ρ)
    (hy : IsGaussTuple (normValuation F) (L ⊔ adjoin k (range x)).val y σ) :
    IsGaussTuple (normValuation F) L.val (Fin.append x y) (Fin.append ρ σ) := by
  classical
  set Lx := L ⊔ adjoin k (range x)
  have hLx : L ≤ Lx := le_sup_left
  refine isGaussTuple_of_norm_le (fun i => Fin.addCases (fun i => by simpa using (norm_le_norm_eval₂_of_isGaussTuple hx).1 i)
    (fun j => by simpa using (norm_le_norm_eval₂_of_isGaussTuple hy).1 j) i) fun p D₀ => ?_
  let xd : (Fin n →₀ ℕ) → Lx := fun d => ∏ i, (⟨x i, mem_sup_adjoin_range_self L x i⟩ : Lx) ^ d i
  let ι : L →+* Lx := ((IntermediateField.inclusion hLx : L →ₐ[k] Lx) : L →+* Lx)
  let P : MvPolynomial (Fin m) Lx := ∑ D ∈ p.support, monomial (rightExponent D) (ι (p.coeff D) * xd (leftExponent D))
  have hxd : ∀ d, ((xd d : Lx) : F) = ∏ i, x i ^ d i := fun d => by simp [xd]
  have hPev : eval₂ (Lx.val : Lx →+* F) y P = eval₂ (L.val : L →+* F) (Fin.append x y) p := by
    rw [eval₂_eq_sum_support L.val (Fin.append x y) p]
    simp only [P, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun D _ => ?_
    conv_rhs => rw [← appendExponent_leftExponent_rightExponent D, prod_pow_appendExponent]
    simp only [Fin.append_left, Fin.append_right, RingHom.coe_coe, map_mul]
    simp only [coe_val]
    rw [appendExponent_leftExponent_rightExponent, hxd, mul_assoc]; rfl
  let qx : MvPolynomial (Fin n) L :=
    ∑ D ∈ p.support.filter (fun D => rightExponent D = rightExponent D₀), monomial (leftExponent D) (p.coeff D)
  have hPc : Lx.val (P.coeff (rightExponent D₀)) = eval₂ (L.val : L →+* F) x qx := by
    simp only [P, qx, coeff_sum, coeff_monomial, eval₂_sum, eval₂_monomial, Finsupp.prod_pow, map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases h1 : rightExponent D = rightExponent D₀
    · rw [if_pos h1, if_pos h1]
      show ((ι _ : Lx) : F) * ((xd _ : Lx) : F) = _
      rw [hxd]; rfl
    · rw [if_neg h1, if_neg h1]; simp
  by_cases hD₀ : D₀ ∈ p.support
  swap
  · rw [notMem_support_iff.1 hD₀]; simp
  have hqc : qx.coeff (leftExponent D₀) = p.coeff D₀ := by
    simp only [qx, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single D₀]
    · simp
    · intro D hD hne
      rw [Finset.mem_filter] at hD
      rw [if_neg]; exact fun h => hne (eq_of_leftExponent_eq_of_rightExponent_eq h hD.2)
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hD₀, rfl⟩ : D₀ ∈ p.support.filter (fun D => rightExponent D = rightExponent D₀)) h
  have h1 := (norm_le_norm_eval₂_of_isGaussTuple hx).2 qx (leftExponent D₀)
  rw [hqc, ← hPc] at h1
  have h2 := (norm_le_norm_eval₂_of_isGaussTuple hy).2 P (rightExponent D₀)
  rw [hPev] at h2
  have e : ‖∏ i, Fin.append x y i ^ D₀ i‖ = ‖∏ i, x i ^ (leftExponent D₀) i‖ * ‖∏ j, y j ^ (rightExponent D₀) j‖ := by
    conv_lhs => rw [← appendExponent_leftExponent_rightExponent D₀, prod_pow_appendExponent]
    simp [norm_mul]
  rw [e, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
