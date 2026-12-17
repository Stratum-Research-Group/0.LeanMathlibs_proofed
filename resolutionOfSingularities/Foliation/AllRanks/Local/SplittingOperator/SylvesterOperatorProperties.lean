import Foliation.AllRanks.Local.SplittingOperator.BoundaryLevelCase
import Foliation.AllRanks.Local.DenseTowers.AdaptedTowerExistence
import Foliation.AllRanks.Local.SplittingOperator.StrictValuationGrowth
namespace Foliation.AllRanks.Local.SplittingOperator end Foliation.AllRanks.Local.SplittingOperator

universe u

namespace Foliation.AllRanks.Local.SplittingOperator

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem twistedSylvesterOp_scaledDerivation_eq {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) (s : ℝ) {d₁ d₂ : Type}
    [Fintype d₁] [Fintype d₂] (A₁ : Matrix d₁ d₁ Ω) (A₂ : Matrix d₂ d₂ Ω) (C : Matrix d₂ d₁ Ω) :
    F.valuePow (-s) • entrywiseDeriv D C + C * A₁ - A₂ * C = twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ C := by
  ext i j
  simp only [twistedSylvesterOp, entrywiseDeriv, scaledDerivation, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  ring

theorem norm_le_of_phi {θ : Derivation k Ω Ω} {m : ℝ} (hm : ((m : ℝ) : EReal) ≤ derivationOrder θ) (h : Ω) :
    ‖θ h‖ ≤ Real.exp (-m) * ‖h‖ := by
  by_cases h0 : h = 0
  · simp [h0]
  have hle : derivationOrder θ ≤ addVal (θ h) - addVal h := by
    unfold derivationOrder
    exact (iInf_le _ h).trans (iInf_le _ h0)
  have h1 : ((m + addValReal h : ℝ) : EReal) ≤ addVal (θ h) := by
    have := hm.trans hle
    rw [nu_of_ne h0] at this
    rw [EReal.coe_add]
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 this
  rw [coe_le_nu_iff'] at h1
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h0
  calc ‖θ h‖ ≤ Real.exp (-(m + addValReal h)) := h1
    _ = Real.exp (-m) * ‖h‖ := by
      rw [addValReal, neg_add, neg_neg, Real.exp_add, Real.exp_log hp]

section
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k Ω Ω} {s : ℝ}

theorem scaledDerivation_add (a b : Ω) : scaledDerivation F D s (a + b) = scaledDerivation F D s a + scaledDerivation F D s b := by
  simp only [scaledDerivation, map_add, mul_add]

theorem scaledDerivation_zero : scaledDerivation F D s 0 = 0 := by simp [scaledDerivation]

theorem norm_scaledDerivation_le (hF : F.IsMonomialFrame) (hs : s ∈ divisibleValueGroup K) {m : ℝ} (hm : ((m : ℝ) : EReal) ≤ derivationOrder D) (h : Ω) :
    ‖scaledDerivation F D s h‖ ≤ Real.exp (s - m) * ‖h‖ := by
  simp only [scaledDerivation, norm_mul]
  rw [norm_xpow hF (Submodule.neg_mem _ hs), neg_neg]
  calc Real.exp s * ‖D h‖ ≤ Real.exp s * (Real.exp (-m) * ‖h‖) :=
        mul_le_mul_of_nonneg_left (norm_le_of_phi hm h) (Real.exp_pos _).le
    _ = Real.exp (s - m) * ‖h‖ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf

theorem norm_scaledDerivation_bounds (hStd : IsStandardFramedSetup K F) (hL8 : DerivationOrderStrict K F) (hsee : IsAdmissibleLevel F D s) :
    (∀ h, ‖scaledDerivation F D s h‖ ≤ ‖h‖) ∧ (∀ h, h ≠ 0 → ‖scaledDerivation F D s h‖ < ‖h‖) := by
  obtain ⟨hD, hs, hlev⟩ := hsee
  have hF := hStd.2
  have hge : ((s : ℝ) : EReal) ≤ derivationOrder D := by
    rcases hlev with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  have hle : ∀ h, ‖scaledDerivation F D s h‖ ≤ ‖h‖ := fun h => by
    have := norm_scaledDerivation_le hF hs hge h; rwa [sub_self, Real.exp_zero, one_mul] at this
  refine ⟨hle, fun h h0 => ?_⟩
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h0
  rcases hlev with hlt | ⟨heq, hlt⟩
  ·
    obtain ⟨m, hsm, hm⟩ : ∃ m : ℝ, s < m ∧ ((m : ℝ) : EReal) ≤ derivationOrder D := by
      induction hφ : derivationOrder D using EReal.rec with
      | bot => rw [hφ] at hlt; exact absurd hlt (not_lt_bot)
      | coe x => rw [hφ] at hlt; exact ⟨x, EReal.coe_lt_coe_iff.1 hlt, le_rfl⟩
      | top => exact ⟨s + 1, by linarith, le_top⟩
    calc ‖scaledDerivation F D s h‖ ≤ Real.exp (s - m) * ‖h‖ := norm_scaledDerivation_le hF hs hm h
      _ < 1 * ‖h‖ := by
        apply mul_lt_mul_of_pos_right _ hp
        have := Real.exp_lt_exp.2 (show s - m < 0 by linarith); rwa [Real.exp_zero] at this
      _ = ‖h‖ := one_mul _
  ·
    have h1 := hL8 hStd D hD hlt h h0
    rw [← heq, nu_of_ne h0, ← EReal.coe_add, coe_lt_nu_iff'] at h1
    simp only [scaledDerivation, norm_mul]
    rw [norm_xpow hF (Submodule.neg_mem _ hs), neg_neg]
    calc Real.exp s * ‖D h‖ < Real.exp s * Real.exp (-(s + addValReal h)) :=
          mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      _ = ‖h‖ := by rw [← Real.exp_add, addValReal]; ring_nf; exact Real.exp_log hp

end

theorem maxNorm_smul {m n : Type} [Fintype m] [Fintype n] (c : Ω) (X : Matrix m n Ω) :
    maxNorm (c • X) = ‖c‖ * maxNorm X := by
  apply le_antisymm
  · exact maxNorm_le (mul_nonneg (norm_nonneg _) (maxNorm_nonneg _)) ((entrywiseNormLE_maxNorm X).smul c)
  · by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]; exact maxNorm_nonneg _
    · have hcp : 0 < ‖c‖ := norm_pos_iff.2 hc
      have e : X = c⁻¹ • (c • X) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      have h1 : maxNorm X ≤ ‖c⁻¹‖ * maxNorm (c • X) := by
        conv_lhs => rw [e]
        exact maxNorm_le (mul_nonneg (norm_nonneg _) (maxNorm_nonneg _)) ((entrywiseNormLE_maxNorm (c • X)).smul c⁻¹)
      rw [norm_inv] at h1
      calc ‖c‖ * maxNorm X ≤ ‖c‖ * (‖c‖⁻¹ * maxNorm (c • X)) := mul_le_mul_of_nonneg_left h1 hcp.le
        _ = maxNorm (c • X) := by rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul]

theorem isIntegralMatrix_iff_maxNorm_le_one {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n Ω) : IsIntegralMatrix X ↔ maxNorm X ≤ 1 :=
  ⟨fun h => maxNorm_le zero_le_one h, fun h => (entrywiseNormLE_maxNorm X).mono h⟩

theorem isSmallMatrix_iff_maxNorm_lt_one {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n Ω) : IsSmallMatrix X ↔ maxNorm X < 1 :=
  ⟨maxNorm_lt_one_of_isSmallMatrix, fun h => isSmallMatrix_of_entrywiseNormLE (entrywiseNormLE_maxNorm X) h⟩

theorem twistedSylvesterOp_additive_isometric_onto {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (hP1 : ExistsChartRescalingDerivation K F)
    (hL8 : DerivationOrderStrict K F) {D : Derivation k Ω Ω} {s : ℝ} (hsee : IsAdmissibleLevel F D s) {d₁ d₂ : ℕ}
    (A₁ : Matrix (Fin d₁) (Fin d₁) Ω) (A₂ : Matrix (Fin d₂) (Fin d₂) Ω) (h₁ : IsIntegralMatrix A₁)
    (h₂ : IsIntegralMatrix A₂) (hS : ResidualSylvesterInjective A₁ A₂) :
    (∀ X Y, twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ (X + Y) = twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ X + twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ Y) ∧
    (∀ X r, EntrywiseNormLE (twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ X) r → EntrywiseNormLE X r) ∧
    (∀ X r, EntrywiseNormLE X r → EntrywiseNormLE (twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ X) r) ∧
    (∀ B : Matrix (Fin d₂) (Fin d₁) Ω, EntrywiseNormLE B 1 → ∃ C, EntrywiseNormLE C 1 ∧ twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ C = B) := by
  classical
  haveI : CompleteSpace Ω := hStd.1.2.2.completeSpace
  have hF := hStd.2
  obtain ⟨hle, hlt⟩ := norm_scaledDerivation_bounds hStd hL8 hsee
  set L := twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ with hL
  have hadd : ∀ X Y, L (X + Y) = L X + L Y := twistedSylvesterOp_add scaledDerivation_add A₁ A₂
  have hlow : ∀ X r, EntrywiseNormLE (L X) r → EntrywiseNormLE X r := twistedSylvesterOp_lower_bound hlt scaledDerivation_zero hS
  have hup : ∀ X r, EntrywiseNormLE X r → EntrywiseNormLE (L X) r := twistedSylvesterOp_upper_bound hle h₁ h₂
  refine ⟨hadd, hlow, hup, ?_⟩
  obtain ⟨hD, hs, hlev⟩ := hsee
  rcases hlev with hlt1 | ⟨heq, hlt2⟩
  ·
    obtain ⟨m, hsm, hm⟩ : ∃ m : ℝ, s < m ∧ ((m : ℝ) : EReal) ≤ derivationOrder D := by
      induction hφ : derivationOrder D using EReal.rec with
      | bot => rw [hφ] at hlt1; exact absurd hlt1 (not_lt_bot)
      | coe x => rw [hφ] at hlt1; exact ⟨x, EReal.coe_lt_coe_iff.1 hlt1, le_rfl⟩
      | top => exact ⟨s + 1, by linarith, le_top⟩
    set q := Real.exp (s - m)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq1 : q < 1 := by
      have := Real.exp_lt_exp.2 (show s - m < 0 by linarith); rwa [Real.exp_zero] at this
    obtain ⟨G, -, hG⟩ := exists_sylvesterRightInv_coeffs (⊤ : IntermediateField k Ω) A₁ A₂ (fun _ _ => trivial)
      (fun _ _ => trivial) (sylvester_injective_of_sylv hS)
    refine surjective_of_isometry_approx L hadd hlow hup hq0 hq1 (fun B N hB => ?_)
    refine ⟨sylvesterRightInv G B, ?_⟩
    have hsp := sylvesterRightInv_spec hG B
    have e : L (sylvesterRightInv G B) - B = (sylvesterRightInv G B).map (scaledDerivation F D s) := by
      rw [hL]; simp only [twistedSylvesterOp]; rw [hsp]; abel
    have hC : EntrywiseNormLE (sylvesterRightInv G B) (q ^ N) := by
      have := twistedSylvesterOp_lower_bound (φ := fun _ => (0 : Ω)) (fun h hh => by simpa using norm_pos_iff.2 hh) rfl hS
        (sylvesterRightInv G B) (q ^ N) (by
          intro i j
          have e2 : twistedSylvesterOp (fun _ => (0 : Ω)) A₁ A₂ (sylvesterRightInv G B) = sylvesterRightInv G B * A₁ - A₂ * sylvesterRightInv G B := by
            ext a b; simp [twistedSylvesterOp]
          rw [e2, hsp]; exact hB i j)
      exact this
    rw [e]
    intro i j
    simp only [Matrix.map_apply]
    calc ‖scaledDerivation F D s (sylvesterRightInv G B i j)‖ ≤ q * ‖sylvesterRightInv G B i j‖ := norm_scaledDerivation_le hF hs hm _
      _ ≤ q * q ^ N := mul_le_mul_of_nonneg_left (hC i j) hq0
      _ = q ^ (N + 1) := by rw [pow_succ, mul_comm]
  ·
    obtain ⟨q₀, hq₀0, hq₀1, hcore⟩ := exists_contracting_approx_boundaryLevel hStd hP1 hD hs heq.symm hlt2 A₁ A₂ h₁ h₂ hS
    set q := max q₀ (1 / 2)
    have hq0 : 0 ≤ q := le_max_of_le_right (by norm_num)
    have hq1 : q < 1 := max_lt hq₀1 (by norm_num)
    have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right q₀ (1 / 2))
    refine surjective_of_isometry_approx L hadd hlow hup hq0 hq1 (fun B N hB => ?_)
    set r := q ^ N
    have hr : 0 < r := pow_pos hqpos N
    have hr1 : r ≤ 1 := pow_le_one₀ hq0 hq1.le
    obtain ⟨C, -, hCe⟩ := hcore B (hB.mono hr1) (r / 2) (by positivity)
    have hmC : maxNorm C ≤ r := by
      have h1 : EntrywiseNormLE (L C) (max r (max (q₀ * maxNorm C) (r / 2))) := by
        have e : L C = B + (L C - B) := by abel
        rw [e]; exact hB.add hCe
      have h2 := maxNorm_le (le_max_of_le_left hr.le) (hlow _ _ h1)
      by_contra hc
      push_neg at hc
      have h3 : maxNorm C ≤ max (q₀ * maxNorm C) (r / 2) := by
        rcases le_max_iff.1 h2 with h | h
        · linarith
        · exact h
      rcases le_max_iff.1 h3 with h | h
      · have : maxNorm C * (1 - q₀) ≤ 0 := by nlinarith
        have : maxNorm C ≤ 0 := by
          by_contra h'; push_neg at h'
          have := mul_pos h' (by linarith : 0 < 1 - q₀); linarith
        linarith
      · linarith
    refine ⟨C, hCe.mono (max_le ?_ ?_)⟩
    · calc q₀ * maxNorm C ≤ q * r := mul_le_mul (le_max_left _ _) hmC (maxNorm_nonneg _) hq0
        _ = q ^ (N + 1) := by rw [pow_succ, mul_comm]
    · calc r / 2 = (1 / 2) * r := by ring
        _ ≤ q * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
        _ = q ^ (N + 1) := by rw [pow_succ, mul_comm]

end Foliation.AllRanks.Local.SplittingOperator

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.ThickTowers SplittingOperator

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.twistedSylvesterOp_surjective_of_strict (K : IntermediateField k Ω) (F : MonomialFrame K) (hP1 : Statement.ExistsChartRescalingDerivation K F)
    (hL8 : Statement.DerivationOrderStrict K F) : Statement.TwistedSylvesterSurjective K F := by
  intro hStd D s hsee d₁ d₂ A₁ A₂ h₁ h₂ hS B hB
  obtain ⟨-, -, -, hon⟩ := twistedSylvesterOp_additive_isometric_onto hStd hP1 hL8 hsee A₁ A₂ h₁ h₂ hS
  obtain ⟨C, hC, hLC⟩ := hon B hB
  exact ⟨C, hC, by rw [twistedSylvesterOp_scaledDerivation_eq]; exact hLC⟩

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.riccati_existsUnique_small_of_strict (K : IntermediateField k Ω) (F : MonomialFrame K) (hP1 : Statement.ExistsChartRescalingDerivation K F)
    (hL8 : Statement.DerivationOrderStrict K F) : Statement.RiccatiUniqueSmallSolution K F := by
  intro hStd D s hsee d₁ d₂ A₁₁ A₁₂ A₂₁ A₂₂ h₁₁ h₂₂ h₁₂ h₂₁ hS
  haveI : CompleteSpace Ω := hStd.1.2.2.completeSpace
  obtain ⟨hadd, hlow, hup, hon⟩ := twistedSylvesterOp_additive_isometric_onto hStd hP1 hL8 hsee A₁₁ A₂₂ h₁₁ h₂₂ hS
  have e : ∀ C : Matrix (Fin d₂) (Fin d₁) Ω,
      F.valuePow (-s) • Statement.entrywiseDeriv D C + C * A₁₁ - A₂₂ * C = twistedSylvesterOp (scaledDerivation F D s) A₁₁ A₂₂ C :=
    fun C => twistedSylvesterOp_scaledDerivation_eq F D s A₁₁ A₂₂ C
  simp only [e]
  have hρ1 : max (maxNorm A₁₂) (maxNorm A₂₁) < 1 := max_lt (maxNorm_lt_one_of_isSmallMatrix h₁₂) (maxNorm_lt_one_of_isSmallMatrix h₂₁)
  exact riccati_existsUnique_of_isometry _ hadd hlow hup (fun B hB => (hon B hB).imp fun _ h => h.2) A₁₂ A₂₁
    (le_max_of_le_left (maxNorm_nonneg _)) hρ1 ((entrywiseNormLE_maxNorm _).mono (le_max_left _ _))
    ((entrywiseNormLE_maxNorm _).mono (le_max_right _ _))

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.twistedSylvesterOp_isometry_of_strict (K : IntermediateField k Ω) (F : MonomialFrame K) (hL8 : Statement.DerivationOrderStrict K F) :
    Statement.TwistedSylvesterPreservesValue K F := by
  intro hStd D s hsee d₁ d₂ A₁ A₂ h₁ h₂ hS C c hc
  obtain ⟨hle, hlt⟩ := norm_scaledDerivation_bounds hStd hL8 hsee
  have hmn : maxNorm (twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ C) = maxNorm C :=
    le_antisymm (maxNorm_le (maxNorm_nonneg _) (twistedSylvesterOp_upper_bound hle h₁ h₂ C _ (entrywiseNormLE_maxNorm C)))
      (maxNorm_le (maxNorm_nonneg _) (twistedSylvesterOp_lower_bound hlt scaledDerivation_zero hS C _ (entrywiseNormLE_maxNorm _)))
  rw [twistedSylvesterOp_scaledDerivation_eq, isIntegralMatrix_iff_maxNorm_le_one, isIntegralMatrix_iff_maxNorm_le_one, isSmallMatrix_iff_maxNorm_lt_one, isSmallMatrix_iff_maxNorm_lt_one, maxNorm_smul, maxNorm_smul, hmn]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.exists_approxDerivation_topField {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {T : BlockTower Ω}
    (hT : T.IsMaximalThick F) {D : Derivation k Ω Ω} (hD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω) (M : ℝ) :
    ∃ Dsh : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
      ((M : ℝ) : EReal) ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => D h - (Dsh h : Ω)) :=
  exists_derivation_approx_topField hStd hT hD M

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.twistedSylvesterOp_surjective (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.TwistedSylvesterSurjective K F :=
  twistedSylvesterOp_surjective_of_strict K F (DenseTowers.adaptedTowerExists K F) (strictValuationGrowth K F)

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.riccati_existsUnique_small (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.RiccatiUniqueSmallSolution K F :=
  riccati_existsUnique_small_of_strict K F (DenseTowers.adaptedTowerExists K F) (strictValuationGrowth K F)

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.twistedSylvesterOp_isometry (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.TwistedSylvesterPreservesValue K F :=
  twistedSylvesterOp_isometry_of_strict K F (strictValuationGrowth K F)

end Foliation.AllRanks.Local.GoodLocus
