import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CompanionMatrixWeightedDegree
open Polynomial
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable abbrev nontriviallyNormedFieldSubfield (Kc : Subfield Ω) (h : ∃ x ∈ Kc, 1 < ‖x‖) : NontriviallyNormedField Kc where
  __ := SubfieldClass.toNormedField Kc
  non_trivial := by obtain ⟨x, hx, h1⟩ := h; exact ⟨⟨x, hx⟩, h1⟩

noncomputable abbrev normedAlgebraSubfield (Kc : Subfield Ω) : NormedAlgebra Kc Ω where
  __ := (inferInstance : Algebra Kc Ω)
  norm_smul_le c x := le_of_eq (by rw [Algebra.smul_def, norm_mul]; rfl)

theorem norm_sub_le_max_norm_of_isUltrametric (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_coeff_le_one_of_norm_roots_le_one [IsAlgClosed Ω] :
    ∀ (n : ℕ) (P : Polynomial Ω), P.Monic → P.natDegree = n → (∀ l, P.eval l = 0 → ‖l‖ ≤ 1) →
      ∀ i, ‖P.coeff i‖ ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro P hP hn _ i
    rw [eq_one_of_monic_natDegree_zero hP hn, coeff_one]; split_ifs <;> simp
  | succ n ih =>
    intro P hP hn hr i
    obtain ⟨r, hr0⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hfac : (X - C r) * (P /ₘ (X - C r)) = P := (mul_divByMonic_eq_iff_isRoot).2 hr0
    set Q := P /ₘ (X - C r) with hQ
    have hQm : Q.Monic := Monic.of_mul_monic_left (monic_X_sub_C r) (by rw [hfac]; exact hP)
    have hQn : Q.natDegree = n := by
      rw [hQ, natDegree_divByMonic P (monic_X_sub_C r), hn, natDegree_X_sub_C]; rfl
    have hQr : ∀ l, Q.eval l = 0 → ‖l‖ ≤ 1 := fun l hl => hr l (by
      rw [← hfac, eval_mul, hl, mul_zero])
    have hQc := ih Q hQm hQn hQr
    have hr1 : ‖r‖ ≤ 1 := hr r hr0
    rw [← hfac]
    rcases i with _ | a
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact mul_le_one₀ hr1 (norm_nonneg _) (hQc 0)
    · rw [coeff_X_sub_C_mul]
      refine (norm_sub_le_max_norm_of_isUltrametric _ _).trans (max_le (hQc a) ?_)
      rw [norm_mul]; exact mul_le_one₀ hr1 (norm_nonneg _) (hQc _)

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields

namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {Ω : Type u} [NormedField Ω] [NormedAlgebra K Ω]

theorem norm_eq_of_aeval_minpoly_eq_zero {x l : Ω} (hx : IsIntegral K x) (hl : aeval l (minpoly K x) = 0) :
    ‖l‖ = ‖x‖ := by
  have hlint : IsIntegral K l := ⟨minpoly K x, minpoly.monic hx, by rwa [← aeval_def]⟩
  have hxL : x ∈ algebraicClosure K Ω := mem_algebraicClosure_iff'.2 hx
  have hlL : l ∈ algebraicClosure K Ω := mem_algebraicClosure_iff'.2 hlint
  have hmin : minpoly K l = minpoly K x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hl (minpoly.monic hx)).symm
  have e1 := NormedAlgebra.norm_eq_spectralNorm K (⟨x, hxL⟩ : algebraicClosure K Ω)
  have e2 := NormedAlgebra.norm_eq_spectralNorm K (⟨l, hlL⟩ : algebraicClosure K Ω)
  unfold spectralNorm at e1 e2
  have m1 : minpoly K (⟨x, hxL⟩ : algebraicClosure K Ω) = minpoly K x :=
    (minpoly.algHom_eq (algebraicClosure K Ω).val Subtype.val_injective _).symm
  have m2 : minpoly K (⟨l, hlL⟩ : algebraicClosure K Ω) = minpoly K l :=
    (minpoly.algHom_eq (algebraicClosure K Ω).val Subtype.val_injective _).symm
  rw [m1] at e1; rw [m2, hmin] at e2
  change ‖x‖ = _ at e1
  change ‖l‖ = _ at e2
  rw [e1, e2]

variable [IsUltrametricDist Ω]

theorem norm_charpoly_coeff_le_one_of_mulVec_eq_smul [IsAlgClosed Ω] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) K) (γ : Fin n → Ω) (hγ : LinearIndependent K γ) (x : Ω)
    (hx : IsIntegral K x) (hx1 : ‖x‖ ≤ 1) (hA : (A₀.map (algebraMap K Ω)) *ᵥ γ = x • γ) (i : ℕ) :
    ‖(A₀.map (algebraMap K Ω)).charpoly.coeff i‖ ≤ 1 := by
  set q := minpoly K x
  have hmap : aeval (A₀.map (algebraMap K Ω)) q = (aeval A₀ q).map (algebraMap K Ω) := by
    have := Polynomial.aeval_algHom_apply (Algebra.ofId K Ω).mapMatrix A₀ q
    rw [AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    exact this
  have hA0 : aeval A₀ q = 0 := by
    have key := aeval_mulVec_of_mulVec_eq_smul (A₀.map (algebraMap K Ω)) γ x hA q
    rw [minpoly.aeval, zero_smul, hmap] at key
    ext j k
    have hrow : ∑ k', (aeval A₀ q) j k' • γ k' = 0 := by
      have := congrFun key j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
        ← Algebra.smul_def] at this
      exact this
    exact Fintype.linearIndependent_iff.1 hγ _ hrow k
  have hroots : ∀ l, (A₀.map (algebraMap K Ω)).charpoly.eval l = 0 → ‖l‖ ≤ 1 := by
    intro l hl
    have h1 : aeval (A₀.map (algebraMap K Ω)) q = 0 := by rw [hmap, hA0]; simp
    have h2 := aeval_eq_zero_of_charpoly_eval_eq_zero (A₀.map (algebraMap K Ω)) q h1 l hl
    rw [norm_eq_of_aeval_minpoly_eq_zero hx h2]; exact hx1
  exact norm_coeff_le_one_of_norm_roots_le_one _ _ (Matrix.charpoly_monic _) rfl hroots i

end

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
