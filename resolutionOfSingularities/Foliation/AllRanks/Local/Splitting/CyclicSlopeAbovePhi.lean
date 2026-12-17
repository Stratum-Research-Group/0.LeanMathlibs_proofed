import Foliation.AllRanks.Local.Splitting.SplitStableSubspace

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem anchorOrder_lt_cyclicSlope_of_trace_lemmas (K : IntermediateField k Ω) (F : MonomialFrame K) (h6 : LatticeInterSubspaceSummand Ω) (h7a : TraceChangeOfBasis k Ω)
    (h7b : ConnMatrixValueGtOfLattice k Ω) (h10 : IntegralNonNilpotentAtLevel K F) : CyclicLevelGtPhi K F := by
  intro hStd A hA N X hlt hst d E Bs hd hE hsub v α hcyc
  classical
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hk : CharZero k := hStd.1.1
  have : IsAlgClosed Ω := hS.isAlgClosed
  have hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1 := fun n hn => by
    have h1 : ((n : ℕ) : Ω) = algebraMap k Ω (n : k) := by simp
    rw [h1]; exact hS.norm_algebraMap_eq_one _ (Nat.cast_ne_zero.2 hn)
  have hne_top : A.anchorOrder X ≠ ⊤ := ne_top_of_lt hlt
  have hne_bot : A.anchorOrder X ≠ ⊥ := phi_ne_bot_of_boundedDerivations (algebroid_anchor_mem_boundedDerivations A hA X)
  set φ := (A.anchorOrder X).toReal with hφdef
  have hφ : A.anchorOrder X = φ := (EReal.coe_toReal hne_top hne_bot).symm
  have hphi' : derivationOrder (A.anchor X) = (φ : EReal) := hφ
  have h0 : (φ : EReal) < A.anchorOrderOnBase F X := by rw [← hφ]; exact lt_of_lt_of_le hlt (min_le_left _ _)
  have hD : ∀ h : Ω, h ≠ 0 → (φ : EReal) + addVal h < addVal (A.anchor X h) := fun h hh => by
    rw [← hphi']; exact strictValuationGrowth K F hStd (A.anchor X) (algebroid_anchor_mem_boundedDerivations A hA X) (by rw [hphi']; exact h0) h hh
  by_contra hle
  push Not at hle
  rw [hφ] at hle
  rcases cyclicSlope_eq_top_or_mem_divisibleValueGroup hS α with htop | ⟨s, hsG, hsE⟩
  · rw [htop] at hle; exact absurd hle (not_le.2 (EReal.coe_lt_top φ))
  rw [hsE, EReal.coe_le_coe_iff] at hle
  have hlev : IsAdmissibleLevel F (A.anchor X) s := by
    refine ⟨algebroid_anchor_mem_boundedDerivations A hA X, hsG, ?_⟩
    rcases hle.lt_or_eq with hl | he
    · left; rw [hphi']; exact EReal.coe_lt_coe_iff.2 hl
    · right; exact ⟨by rw [hphi', he], by rw [hphi']; exact h0⟩
  obtain ⟨-, -, hcv, -⟩ := h10 hStd (A.anchor X) d Bs s hlev
  obtain ⟨hPu, hAint, -, hnil⟩ := hcv v α hcyc hsE
  set P₀ := scaledCompanionBasis F (A.anchor X) Bs v s with hP₀
  set G := Statement.gaugeTransform (A.anchor X) Bs P₀ with hG
  obtain ⟨lam, hlamr, hlam1⟩ := exists_eigenvalue_norm_eq_one (F.valuePow (-s) • G) hAint hnil
  have hchi : IsIntegralPoly (F.valuePow (-s) • G).charpoly := fun n => Foliation.AllRanks.Local.SplittingOperator.charpoly_coeff_norm_le_one_of_isIntegralMatrix hAint n
  obtain ⟨P₁, P₂, -, -, hip1, hip2, hfac, hcop, -, hθ, -, hP₁lam⟩ :=
    exists_residue_factorisation _ (Matrix.charpoly_monic _) hchi lam hlamr
  have hcong : PolyResidueEq (F.valuePow (-s) • G).charpoly (P₁ * P₂) := fun n => by rw [hfac, sub_self]; simp
  obtain ⟨d₁, f₁, Z, hd₁, hf₁, heqZ, hZi, hZs⟩ :=
    exists_stable_subspace_integral_factor hStd h6 hlev G hAint P₁ P₂ hip1 hip2 hcop hcong lam hlamr hP₁lam

  have hGP : G * P₀ = entrywiseDeriv (A.anchor X) P₀ + P₀ * Bs := gauge_mul_eq_entrywiseDeriv_add _ Bs P₀ hPu
  have heq : entrywiseDeriv (A.anchor X) (f₁ * P₀ * E) + f₁ * P₀ * E * N.connMatrixAt X = Z * (f₁ * P₀ * E) := by
    have e1 : entrywiseDeriv (A.anchor X) (f₁ * P₀) + f₁ * P₀ * Bs = Z * (f₁ * P₀) := by
      rw [entrywiseDeriv_mul_rect, Matrix.mul_assoc f₁ P₀ Bs, add_assoc, ← Matrix.mul_add, ← hGP, ← Matrix.mul_assoc,
        ← Matrix.add_mul, heqZ, Matrix.mul_assoc]
    rw [entrywiseDeriv_mul_rect, Matrix.mul_assoc (f₁ * P₀) E, add_assoc, ← Matrix.mul_add, hsub, ← Matrix.mul_assoc,
      ← Matrix.add_mul, e1, Matrix.mul_assoc]
  have hind : LinearIndependent Ω (f₁ * P₀ * E) := by
    show LinearIndependent Ω (fun i => (f₁ * P₀ * E) i)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c ᵥ* (f₁ * P₀ * E) = 0 := by rw [Matrix.vecMul_eq_sum]; exact hc
    rw [← Matrix.vecMul_vecMul] at h0
    have h1 : c ᵥ* (f₁ * P₀) = 0 := by
      have := (Fintype.linearIndependent_iff.1 hE) (c ᵥ* (f₁ * P₀)) (by rw [← Matrix.vecMul_eq_sum]; exact h0)
      exact _root_.funext this
    rw [← Matrix.vecMul_vecMul] at h1
    have h2 : c ᵥ* f₁ = 0 := by
      have := congrArg (· ᵥ* P₀⁻¹) h1
      simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
      rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv P₀ hPu, Matrix.mul_one] at this
    have h3 := (Fintype.linearIndependent_iff.1 hf₁) c (by rw [← Matrix.vecMul_eq_sum]; exact h2)
    exact h3
  obtain ⟨Pst, hPst, hGst⟩ := hst
  rw [hφ] at hGst
  have htr := lt_nu_trace_stableSubspace h6 h7a h7b (A.anchor X) φ hD (N.connMatrixAt X) Pst hPst hGst (f₁ * P₀ * E) hind Z heq

  have hnorm : ‖(F.valuePow (-s) • Z).trace‖ = 1 :=
    norm_trace_eq_one_of_eigenvalues_congr hres (F.valuePow (-s) • Z) hd₁ lam hlam1 fun θ hθr => hθ θ (norm_eval_eigenvalue_lt_one hZs hθr)
  have hx : ‖F.valuePow (-s)‖ = Real.exp s := by
    rw [Curves.Local.Derivations.norm_xpow_eq_exp_neg hStd.2 (Submodule.neg_mem _ hsG), neg_neg]
  rw [Matrix.trace_smul, smul_eq_mul, norm_mul, hx] at hnorm
  have htZ : ‖Z.trace‖ = Real.exp (-s) := by
    have h1 : Real.exp (-s) * (Real.exp s * ‖Z.trace‖) = Real.exp (-s) := by rw [hnorm, _root_.mul_one]
    rwa [← _root_.mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, _root_.one_mul] at h1
  have htZ0 : Z.trace ≠ 0 := fun h => by rw [h, norm_zero] at htZ; exact (Real.exp_pos _).ne' htZ.symm
  rw [nu_eq_addValReal htZ0, addValReal, htZ, Real.log_exp, neg_neg, EReal.coe_lt_coe_iff] at htr
  linarith

end Foliation.AllRanks.Local.Splitting
