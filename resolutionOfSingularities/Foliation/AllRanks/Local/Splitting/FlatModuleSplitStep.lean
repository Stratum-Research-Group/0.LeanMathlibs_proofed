import Foliation.AllRanks.Local.Splitting.TraceTwistSubmodules

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem hat_single (A : AlgebroidData k Ω) (j : Fin A.ρ) : A.anchor (Pi.single j 1) = A.basisAnchor j := by
  unfold AlgebroidData.anchor
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (by simp)]
  simp

theorem connMatrixAt_single {A : AlgebroidData k Ω} (M : AlgebroidModule A) (j : Fin A.ρ) : M.connMatrixAt (Pi.single j 1) = M.connMatrix j := by
  unfold AlgebroidModule.connMatrixAt
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (by simp)]
  simp

theorem linearIndependent_one_rows {q : ℕ} : LinearIndependent Ω (1 : Matrix (Fin q) (Fin q) Ω) := by
  have : (1 : Matrix (Fin q) (Fin q) Ω) = fun i => Pi.basisFun Ω (Fin q) i := by
    ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this]; exact (Pi.basisFun Ω (Fin q)).linearIndependent

theorem exists_split_of_sees_traceless {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h7a : TraceChangeOfBasis k Ω)
    (h10 : IntegralNonNilpotentAtLevel K F) (h12 : UniqueResidueSplitting K F) (h12B : ResidueSplittingSubmodules K F) {A : AlgebroidData k Ω} (hA : A.IsLieRinehart)
    (N₂ : AlgebroidModule A) (hF2 : N₂.IsFlat) (hNo : IsotropyActsNonNilpotently N₂) (M : AlgebroidModule A) (hFM : M.IsFlat) (hq : 0 < M.rank)
    (X : Fin A.ρ → Ω) (s : ℝ)
    (hsee : ModuleSees F (M.twist fun j => (M.rank : Ω)⁻¹ * (M.connMatrix j).trace) X s) :
    ∃ V₁ V₂ : Submodule Ω (Fin M.rank → Ω), IsCompl V₁ V₂ ∧ V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧
      (∀ j, IsNablaStable (A.basisAnchor j) (M.connMatrix j) V₁) ∧ (∀ j, IsNablaStable (A.basisAnchor j) (M.connMatrix j) V₂) := by
  classical
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hk : CharZero k := hStd.1.1
  have : IsAlgClosed Ω := hS.isAlgClosed
  have hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1 := fun n hn => by
    have h1 : ((n : ℕ) : Ω) = algebraMap k Ω (n : k) := by simp
    rw [h1]; exact hS.norm_algebraMap_eq_one _ (Nat.cast_ne_zero.2 hn)
  have hq0 : (M.rank : Ω) ≠ 0 := fun h => by
    have := hres M.rank hq.ne'; rw [h, norm_zero] at this; exact zero_ne_one this
  set β : Fin A.ρ → Ω := fun j => (M.rank : Ω)⁻¹ * (M.connMatrix j).trace with hβ
  have hcinv : ∀ j, A.basisAnchor j ((M.rank : Ω)⁻¹) = 0 := fun j => by
    have : ((M.rank : Ω))⁻¹ = algebraMap k Ω ((M.rank : k)⁻¹) := by simp
    rw [this, Derivation.map_algebraMap]
  have hcoc := trace_cocycle M hFM _ hcinv
  have hFM' : (M.twist β).IsFlat := twist_flat M hFM β hcoc
  obtain ⟨hX0, hlev, hcase⟩ := hsee
  set D := A.anchor X with hD
  set B' : Matrix (Fin M.rank) (Fin M.rank) Ω := (M.twist β).connMatrixAt X with hB'

  obtain ⟨-, -, hcv, heig⟩ := h10 hStd D M.rank B' s hlev
  obtain ⟨P, hPu, hInt, hnil⟩ : ∃ P : Matrix (Fin M.rank) (Fin M.rank) Ω, IsUnit P.det ∧
      IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform D B' P) ∧ ¬ IsSmallMatrix ((F.valuePow (-s) • Statement.gaugeTransform D B' P) ^ M.rank) := by
    rcases hcase with ⟨-, v, α, hcyc, hsE⟩ | ⟨hD0, hsE⟩
    · obtain ⟨h1, h2, -, h4⟩ := hcv v α hcyc hsE
      exact ⟨_, h1, h2, h4⟩
    · exact heig hD0 hsE
  set A' := F.valuePow (-s) • Statement.gaugeTransform D B' P with hA'

  have htrB' : B'.trace = 0 := by
    show (∑ j, X j • ((M.connMatrix j) - β j • (1 : Matrix (Fin M.rank) (Fin M.rank) Ω))).trace = 0
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hβ]
    simp only [smul_eq_mul]
    rw [mul_comm ((M.rank : Ω)⁻¹), _root_.mul_assoc, inv_mul_cancel₀ hq0, _root_.mul_one, sub_self, MulZeroClass.mul_zero]
  have htrG : (Statement.gaugeTransform D B' P).trace = D P.det / P.det := by
    have := h7a D M.rank M.rank B' 1 P B' (Statement.gaugeTransform D B' P) P linearIndependent_one_rows hPu (by rw [Matrix.mul_one])
      (by rw [entrywiseDeriv_one', zero_add, Matrix.one_mul, Matrix.mul_one]) (gauge_mul_eq_entrywiseDeriv_add D B' P hPu).symm
    rw [this, htrB', zero_add]
  have hx : ‖F.valuePow (-s)‖ = Real.exp s := by
    rw [Curves.Local.Derivations.norm_xpow_eq_exp_neg hStd.2 (Submodule.neg_mem _ hlev.2.1), neg_neg]
  have htr : ‖A'.trace‖ < 1 := by
    have hdet0 : P.det ≠ 0 := isUnit_iff_ne_zero.1 hPu
    rw [hA', Matrix.trace_smul, smul_eq_mul, htrG, norm_mul, hx]
    have h1 := lt_nu_derivation_div hdet0 (nu_apply_gt_of_isAdmissibleLevel hStd hlev _ hdet0)
    have h2 := norm_lt_of_lt_nu h1
    calc Real.exp s * ‖D P.det / P.det‖ < Real.exp s * Real.exp (-s) :=
          mul_lt_mul_of_pos_left h2 (Real.exp_pos s)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  obtain ⟨lam, hlamr, hlam1⟩ := exists_eigenvalue_norm_eq_one A' hInt hnil
  have hchi : IsIntegralPoly A'.charpoly := fun n => Foliation.AllRanks.Local.SplittingOperator.charpoly_coeff_norm_le_one_of_isIntegralMatrix hInt n
  obtain ⟨P₁, P₂, hm1, hm2, hip1, hip2, hfac, hcop, hdeg1, -, hP2, hP₁lam⟩ :=
    exists_residue_factorisation _ (Matrix.charpoly_monic _) hchi lam hlamr
  have hdeg2 : 1 ≤ P₂.natDegree := by
    by_contra h0
    have h0' : P₂.natDegree = 0 := by omega
    have hall := hP2 h0'
    have := norm_trace_eq_one_of_eigenvalues_congr hres A' hq lam hlam1 fun θ hθ =>
      hall θ ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hθ)
    rw [this] at htr; exact lt_irrefl _ htr
  have hcong : PolyResidueEq A'.charpoly (P₁ * P₂) := fun n => by rw [hfac, sub_self]; simp
  obtain ⟨M₁, M₂, hsplit, -⟩ := h12 hStd D s hlev M.rank B' P P₁ P₂ hPu hInt hm1 hm2 hip1 hip2 hdeg1 hdeg2 hcop hcong
  have hstab := h12B hStd A hA N₂ hF2 hNo (M.twist β) hFM' X s hlev P P₁ P₂ hPu hInt hm1 hm2 hip1 hip2 hdeg1
    hdeg2 hcop hcong M₁ M₂ hsplit
  have hst : ∀ j, IsNablaStable (A.basisAnchor j) (M.connMatrix j) M₁ ∧ IsNablaStable (A.basisAnchor j) (M.connMatrix j) M₂ := by
    intro j
    obtain ⟨h1, h2⟩ := hstab (Pi.single j 1)
    rw [hat_single, connMatrixAt_single] at h1 h2
    exact ⟨stable_of_twist _ _ (β j) _ h1, stable_of_twist _ _ (β j) _ h2⟩
  obtain ⟨hcompl, -, -, -, hres'⟩ := hsplit

  have hnz : ∀ (Mi : Submodule Ω (Fin M.rank → Ω)) (Qi : Polynomial Ω), ((Mi = M₁ ∧ Qi = P₁) ∨ (Mi = M₂ ∧ Qi = P₂)) →
      ∀ θ, A'.charpoly.IsRoot θ → Qi.eval θ = 0 → Mi ≠ ⊥ := by
    intro Mi Qi hMi θ hθ hPθ hbot
    obtain ⟨c, hci, ⟨i₀, hi₀⟩, hc⟩ := exists_integral_left_eigenvector A' hθ
    have hcP : c ᵥ* aeval A' Qi = 0 := by rw [vecMul_aeval_of_left_eigenvector A' hc, hPθ, zero_smul]
    obtain ⟨w, hw, -, hws⟩ := (hres' Mi Qi hMi).2 c hci (by rw [hcP]; intro j; simp)
    rw [hbot, Submodule.mem_bot] at hw
    have := hws i₀
    rw [hw, Matrix.zero_vecMul, zero_sub, Pi.neg_apply, norm_neg, hi₀] at this
    exact lt_irrefl _ this
  have hne1 : M₁ ≠ ⊥ := hnz M₁ P₁ (Or.inl ⟨rfl, rfl⟩) lam hlamr hP₁lam
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_root P₂ (by
    rw [Polynomial.degree_eq_natDegree hm2.ne_zero]; exact_mod_cast (show P₂.natDegree ≠ 0 by omega))
  have hνχ : A'.charpoly.IsRoot ν := by rw [Polynomial.IsRoot, hfac, eval_mul, hν, MulZeroClass.mul_zero]
  have hne2 : M₂ ≠ ⊥ := hnz M₂ P₂ (Or.inr ⟨rfl, rfl⟩) ν hνχ hν
  exact ⟨M₁, M₂, hcompl, hne1, hne2, fun j => (hst j).1, fun j => (hst j).2⟩

end Foliation.AllRanks.Local.Splitting
