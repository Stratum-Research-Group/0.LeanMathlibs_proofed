import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PairExpansionCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_pow {z : Subalgebra vk.integer K} {T : K} (hT : IsUnitIn z T) (n : ℕ) : IsUnitIn z (T ^ n) :=
  ⟨z.pow_mem hT.1 n, pow_ne_zero n hT.2.1, by rw [← inv_pow]; exact z.pow_mem hT.2.2 n⟩

theorem isUnitIn_det_logJacobian {σ : Type} [Fintype σ] [DecidableEq σ] (t q : LocalPresentation vk K) (e : Fin q.N ≃ σ) (x' : σ → K)
    (ε : σ → Bool) (T : K) (z : Subalgebra vk.integer K) (s0 : Fin t.N) (hT : IsUnitIn z T) (hx0 : ∀ j, ε j = true → x' j ≠ 0)
    (hq : IsTranslationBy q.τ (fun a => x' (e a)) (fun a => ε (e a)) X T) (hqT : q.τ T = C T)
    (htT : t.τ T = C T * (1 + X s0)) (τ : K → MvPowerSeries (expansionOfList [t, q]).σ K) (hτ : ∀ f, τ f = (expansionOfList [t, q]).τ f) :
    IsUnitIn z (Matrix.det (Matrix.of fun (r l : σ ⊕ Unit) =>
      coeff (Finsupp.single ((Sum.elim (fun j => wordSecondVar t q (e.symm j))
        (fun _ => wordFirstVar t q s0)) l) 1)
      (if Sum.elim ε (fun _ => true) r then C ((Sum.elim x' (fun _ => T)) r)⁻¹ * τ ((Sum.elim x' (fun _ => T)) r)
        else τ ((Sum.elim x' (fun _ => T)) r)))) := by
  set M := (Matrix.of fun (r l : σ ⊕ Unit) =>
      coeff (Finsupp.single ((Sum.elim (fun j => wordSecondVar t q (e.symm j))
        (fun _ => wordFirstVar t q s0)) l) 1)
      (if Sum.elim ε (fun _ => true) r then C ((Sum.elim x' (fun _ => T)) r)⁻¹ * τ ((Sum.elim x' (fun _ => T)) r)
        else τ ((Sum.elim x' (fun _ => T)) r))) with hM
  have hqb : ∀ f a, coeff (Finsupp.single (wordSecondVar t q a) 1) (τ f) = coeff (Finsupp.single a 1) (q.τ f) := by
    intro f a; rw [hτ]; exact coeff_wordSecondVar_expansionOfList_pair t q f a
  have htb : ∀ f s, coeff (Finsupp.single (wordFirstVar t q s) 1) (τ f) = coeff (Finsupp.single s 1) (t.τ f) := by
    intro f s; rw [hτ]; exact coeff_wordFirstVar_expansionOfList_pair t q f s
  have hsne : ∀ a : Fin q.N, (Finsupp.single a 1 : Fin q.N →₀ ℕ) ≠ 0 := fun a => Finsupp.single_ne_zero.2 one_ne_zero
  have h21 : M.toBlocks₂₁ = 0 := by
    ext r j
    simp only [Matrix.toBlocks₂₁, hM, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, if_true, Matrix.zero_apply]
    rw [coeff_C_mul, hqb, hqT, coeff_C, if_neg (hsne _), mul_zero]
  have h22 : M.toBlocks₂₂ = 1 := by
    ext r l
    simp only [Matrix.toBlocks₂₂, hM, Matrix.of_apply, Sum.elim_inr, if_true, Matrix.one_apply_eq,
      Subsingleton.elim r l]
    rw [coeff_C_mul, htb, htT, coeff_C_mul, map_add, coeff_one,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero), coeff_X, if_pos rfl, zero_add, mul_one,
      inv_mul_cancel₀ hT.2.1]
  have h11 : M.toBlocks₁₁ = T • (1 : Matrix σ σ K) := by
    ext j j'
    show coeff (Finsupp.single (wordSecondVar t q (e.symm j')) 1)
      (if ε j = true then C (x' j)⁻¹ * τ (x' j) else τ (x' j)) = (T • (1 : Matrix σ σ K)) j j'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hqj := hq (e.symm j)
    simp only [Equiv.apply_symm_apply] at hqj
    have hX : coeff (Finsupp.single (e.symm j') 1) (X (e.symm j) : MvPowerSeries (Fin q.N) K) =
        if j = j' then 1 else 0 := by
      rw [coeff_X]
      by_cases h : j = j'
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'
        exact h (e.symm.injective (Finsupp.single_left_injective one_ne_zero h').symm)
    have hc1 : coeff (Finsupp.single (e.symm j') 1) (1 : MvPowerSeries (Fin q.N) K) = 0 := by
      rw [coeff_one, if_neg (hsne _)]
    have hcC : coeff (Finsupp.single (e.symm j') 1) (C (x' j) : MvPowerSeries (Fin q.N) K) = 0 := by
      rw [coeff_C, if_neg (hsne _)]
    by_cases hε : ε j = true
    · rw [if_pos hε] at hqj ⊢
      rw [coeff_C_mul, hqb, hqj, coeff_C_mul, map_add, hc1, coeff_C_mul, hX, zero_add,
        ← mul_assoc, inv_mul_cancel₀ (hx0 j hε), one_mul]
    · rw [if_neg hε] at hqj ⊢
      rw [hqb, hqj, map_add, hcC, coeff_C_mul, hX, zero_add]
  rw [← Matrix.fromBlocks_toBlocks M, h21, h11, h22, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, mul_one, mul_one]
  exact isUnitIn_pow hT _
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
