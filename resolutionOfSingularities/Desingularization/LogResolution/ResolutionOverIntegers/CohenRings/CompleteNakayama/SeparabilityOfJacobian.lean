import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.SeparableJacobian

open KaehlerDifferential

variable {K' L' : Type u} [Field K'] [Field L'] [Algebra K' L']

theorem eq_zero_of_mulVec_eq_zero_of_det_ne_zero {V : Type*} [AddCommGroup V] [Module L' V] {d : ℕ} (M : Matrix (Fin d) (Fin d) L')
    (hM : M.det ≠ 0) (w : Fin d → V) (hw : ∀ i, ∑ k, M i k • w k = 0) (k : Fin d) : w k = 0 := by
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have h1 : ∑ i, M⁻¹ k i • (∑ j, M i j • w j) = 0 := by simp [hw]
  have h2 : ∑ i, M⁻¹ k i • (∑ j, M i j • w j) = ∑ j, (M⁻¹ * M) k j • w j := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [h2, hinv] at h1
  simpa [Matrix.one_apply, ite_smul] using h1

theorem derivation_pow_char_eq_zero (p : ℕ) [CharP L' p] (x : L') : D K' L' (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L', CharP.cast_eq_zero, zero_smul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.SeparableJacobian

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open KaehlerDifferential Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.SeparableJacobian

theorem isSeparableOfPBasisJacobianDetNeZero (p : ℕ) [Fact p.Prime] : IsSeparableOfPBasisJacobianDetNeZero.{u} p := by
  intro K' L' _ _ _ _ _ d t' ht u M hM hD
  have hrel : ∀ i, ∑ k, M i k • D K' L' (t' k) = 0 := by
    intro i
    have h := congrArg (((D K' L').restrictScalars ℤ).liftKaehlerDifferential) (hD i)
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul,
      Derivation.coe_restrictScalars] at h
    rw [← h]
    exact (D K' L').map_algebraMap _
  have hz : ∀ k, D K' L' (t' k) = 0 := eq_zero_of_mulVec_eq_zero_of_det_ne_zero M hM _ hrel
  have hmono : ∀ α : Fin d → Fin p, D K' L' (NilpotentLifting.monomial t' α) = 0 := by
    intro α
    unfold NilpotentLifting.monomial
    refine Finset.prod_induction _ (fun x => D K' L' x = 0) (fun a b ha hb => ?_) (by simp) (fun i _ => ?_)
    · simp [Derivation.leibniz, ha, hb]
    · simp [Derivation.leibniz_pow, hz]
  have hall : ∀ x : L', D K' L' x = 0 := by
    intro x
    obtain ⟨c, hc, -⟩ := ht x
    rw [hc, map_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    simp [Derivation.leibniz, hmono, derivation_pow_char_eq_zero p]
  have hsub : Subsingleton Ω[L'⁄K'] := by
    have htop : (⊤ : Submodule L' Ω[L'⁄K']) ≤ ⊥ := by
      rw [← span_range_derivation K' L', Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      simp [hall x]
    refine ⟨fun a b => ?_⟩
    have ha := htop (Submodule.mem_top (x := a))
    have hb := htop (Submodule.mem_top (x := b))
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]
  haveI : Algebra.FormallyUnramified K' L' := ⟨hsub⟩
  exact Algebra.FormallyUnramified.isSeparable K' L'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
