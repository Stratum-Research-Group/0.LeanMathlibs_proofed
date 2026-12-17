import Foliation.Curves.LocalToGlobal.ChartValueBounds

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def gammaAddValAStar (S : StrictHenselianSetting k Ω E) (γ : ℝ) : ℝ := γ + addValReal S.residueDerivationLeadingCoeff

open Classical in

noncomputable def sZero (S : StrictHenselianSetting k Ω E) (γ : ℝ) : ℝ :=
  if S.ExistsNonzeroParamResidue then 0 else if S.ParamResiduesZeroAndResidueDerivationNeZero then (min S.minSlope (gammaAddValAStar S γ : EReal)).toReal else S.minSlope.toReal

noncomputable def mBound (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (d : S.extendedTower.Index → Ω × ℝ) (γ : ℝ) : ℝ :=
  Ch.minScale + Ch.scaleConstant + S.centreBound Cq d + 2 * S.dim * |sZero S γ| + |sZero S γ| + |eAToReal S| + 2

theorem CT_nonneg (Cq : Ω → ℝ) (d : S.extendedTower.Index → Ω × ℝ) : 0 ≤ S.centreBound Cq d := le_max_left _ _

theorem rho_add_le_CT (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) : c.radius p + Cq (c.center p) ≤ S.centreBound Cq c.dataPairs :=
  le_trans (le_ciSup (f := fun p => (c.dataPairs p).2 + Cq (c.dataPairs p).1) (Set.finite_range _).bddAbove p)
    (le_max_right _ _)

theorem derivationToFun_zero_derivation (a : Ω) : derivationToFun (0 : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) a = 0 := by
  unfold derivationToFun; split_ifs <;> simp

theorem minSlope_ne_top_of_paramResiduesZeroAndResidueDerivationZero (hS : S.IsStandard) {Ch : ExpansionChoices S} (hD6 : ResidueDerivationExtension S Ch) (hB0 : S.ParamResiduesZeroAndResidueDerivationZero) : S.minSlope ≠ ⊤ :=
  hS.minSlope_ne_top hB0.1 fun h hh => by rw [(hD6 hB0.1).1 h hh, hB0.2, derivationToFun_zero_derivation]

theorem gammaAddValAStar_mem_divisibleValueGroup (hS : S.IsStandard) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : gammaAddValAStar S γ ∈ divisibleValueGroup S.residueField :=
  add_mem hγ (addValReal_mem_divisibleValueGroup hS _)

theorem paramResiduesZeroAndResidueDerivationZero_of_not_existsNonzeroParamResidue_not_paramResiduesZeroAndResidueDerivationNeZero (hA : ¬ S.ExistsNonzeroParamResidue) (hB1 : ¬ S.ParamResiduesZeroAndResidueDerivationNeZero) : S.ParamResiduesZeroAndResidueDerivationZero :=
  ⟨hA, by by_contra h; exact hB1 ⟨hA, h⟩⟩

theorem sZero_mem_divisibleValueGroup_and_cases (hS : S.IsStandard) {Ch : ExpansionChoices S} (hD6 : ResidueDerivationExtension S Ch) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    sZero S γ ∈ divisibleValueGroup S.residueField ∧ (S.ExistsNonzeroParamResidue → sZero S γ = 0) ∧ (S.ParamResiduesZeroAndResidueDerivationZero → (sZero S γ : EReal) = S.minSlope) ∧
      (S.ParamResiduesZeroAndResidueDerivationNeZero → (sZero S γ : EReal) = min S.minSlope (gammaAddValAStar S γ : EReal)) := by
  classical
  have hmin : IsTopOrMemGammaQ S (min S.minSlope (gammaAddValAStar S γ : EReal)) :=
    isTopOrMemGammaQ_min (isTopOrMemGammaQ_minSlope hS) (Or.inr ⟨_, gammaAddValAStar_mem_divisibleValueGroup hS hγ, rfl⟩)
  have hminT : min S.minSlope (gammaAddValAStar S γ : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (min_le_right _ _)
  by_cases hA : S.ExistsNonzeroParamResidue
  · refine ⟨?_, fun _ => ?_, fun h => absurd hA h.1, fun h => absurd hA h.1⟩ <;> simp [sZero, hA]
  · by_cases hB1 : S.ParamResiduesZeroAndResidueDerivationNeZero
    · have e : sZero S γ = (min S.minSlope (gammaAddValAStar S γ : EReal)).toReal := by simp [sZero, hA, hB1]
      refine ⟨?_, fun h => absurd h hA, fun h => absurd hB1 (fun h' => h'.2 h.2), fun _ => ?_⟩
      · rw [e]; exact (toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ hmin hminT).1
      · rw [e]; exact ((toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ hmin hminT).2).symm
    · have hB0 := paramResiduesZeroAndResidueDerivationZero_of_not_existsNonzeroParamResidue_not_paramResiduesZeroAndResidueDerivationNeZero hA hB1
      have hT := minSlope_ne_top_of_paramResiduesZeroAndResidueDerivationZero hS hD6 hB0
      have e : sZero S γ = S.minSlope.toReal := by simp [sZero, hA, hB1]
      refine ⟨?_, fun h => absurd h hA, fun _ => ?_, fun h => absurd h hB1⟩
      · rw [e]; exact (toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ (isTopOrMemGammaQ_minSlope hS) hT).1
      · rw [e]; exact ((toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ (isTopOrMemGammaQ_minSlope hS) hT).2).symm

theorem sZero_le_minSlope (hS : S.IsStandard) {Ch : ExpansionChoices S} (hD6 : ResidueDerivationExtension S Ch) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField)
    (hB : S.NoNonzeroParamResidue) : (sZero S γ : EReal) ≤ S.minSlope := by
  obtain ⟨-, -, h0, h1⟩ := sZero_mem_divisibleValueGroup_and_cases hS hD6 hγ
  by_cases hB1 : S.ParamResiduesZeroAndResidueDerivationNeZero
  · rw [h1 hB1]; exact min_le_left _ _
  · rw [h0 (paramResiduesZeroAndResidueDerivationZero_of_not_existsNonzeroParamResidue_not_paramResiduesZeroAndResidueDerivationNeZero hB hB1)]

theorem mBound_mem_divisibleValueGroup (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) (hD6 : ResidueDerivationExtension S Ch) {Cq : Ω → ℝ}
    {d : S.extendedTower.Index → Ω × ℝ} (hCT : S.centreBound Cq d ∈ divisibleValueGroup S.residueField) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    mBound S Ch Cq d γ ∈ divisibleValueGroup S.residueField := by
  have hs := (sZero_mem_divisibleValueGroup_and_cases hS hD6 hγ).1
  have h1 := one_mem_divisibleValueGroup_of_choices hS hCh
  unfold mBound
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem hCh.minScale_spec.1 hCh.scaleConstant_spec.1) hCT) ?_)
    (Local.Uniformization.abs_mem_divisibleValueGroup hs)) (Local.Uniformization.abs_mem_divisibleValueGroup (eAToReal_mem_divisibleValueGroup hS))) (by
      have := add_mem h1 h1; norm_num at this; exact this)
  have := natCast_mul_mem_divisibleValueGroup (Local.Uniformization.abs_mem_divisibleValueGroup hs) (2 * S.dim)
  push_cast at this; exact this

theorem isScaleChoice_sZero_mBound (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) (hD6 : ResidueDerivationExtension S Ch) {Cq : Ω → ℝ}
    {c : TowerChart S.frame S.extendedTower} (hCT : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    S.IsScaleChoice Ch Cq c (sZero S γ) (mBound S Ch Cq c.dataPairs γ) (gammaAddValAStar S γ) := by
  obtain ⟨hs, hA, hB0, hB1⟩ := sZero_mem_divisibleValueGroup_and_cases hS hD6 hγ
  set s0 := sZero S γ with hs0
  have hMdef : mBound S Ch Cq c.dataPairs γ = Ch.minScale + Ch.scaleConstant + S.centreBound Cq c.dataPairs + 2 * S.dim * |s0| + |s0| + |eAToReal S| + 2 := rfl
  set M := mBound S Ch Cq c.dataPairs γ with hM
  have hC0 := hCh.scaleConstant_spec.2.1
  have hM00 := hCh.minScale_spec.2.1
  have hCT0 := CT_nonneg (S := S) Cq c.dataPairs
  have he0 : (0 : ℝ) ≤ S.dim * |s0| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have ha0 := abs_nonneg s0
  have hea := abs_nonneg (eAToReal S)
  refine ⟨hs, mBound_mem_divisibleValueGroup hS hCh hD6 hCT hγ, hA, hB0, hB1, by linarith, by linarith, by linarith, fun hA' => ?_,
    fun _ => ?_⟩
  · rw [minParamResidueValuation_eq_eAToReal_of_existsNonzeroParamResidue hS hA', ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith [le_abs_self (eAToReal S)]
  · unfold StrictHenselianSetting.errorExponent; linarith [le_abs_self s0]

theorem baseChartExponents_nonneg_mem_divisibleValueGroup (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) (hD6 : ResidueDerivationExtension S Ch) {Cq : Ω → ℝ}
    (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    ∀ N ∈ S.baseChartExponents Ch Cq c (sZero S γ) (mBound S Ch Cq c.dataPairs γ) (gammaAddValAStar S γ), N ∈ divisibleValueGroup S.residueField ∧ 0 ≤ N := by
  have hCT := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc
  obtain ⟨hs, hM, hsA, hsB0, hsB1, hMpos, hMM0, hMC, hMA, hMB⟩ := isScaleChoice_sZero_mBound hS hCh hD6 hCT hγ
  set s0 := sZero S γ with hs0
  set M := mBound S Ch Cq c.dataPairs γ with hMdef
  set CTv := S.centreBound Cq c.dataPairs with hCTv
  have h1 := one_mem_divisibleValueGroup_of_choices hS hCh
  have hC0 := hCh.scaleConstant_spec.2.1
  have hCG := hCh.scaleConstant_spec.1
  have hM00 := hCh.minScale_spec.2.1
  have hM0G := hCh.minScale_spec.1
  have hCT0 : 0 ≤ CTv := CT_nonneg Cq c.dataPairs
  have he0 : (0 : ℝ) ≤ S.dim * |s0| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have habs := Local.Uniformization.abs_mem_divisibleValueGroup hs
  have heabs : (S.dim : ℝ) * |s0| ∈ divisibleValueGroup S.residueField := natCast_mul_mem_divisibleValueGroup habs S.dim
  have hrho : ∀ p, c.radius p ∈ divisibleValueGroup S.residueField := fun p => (hc.isBlockData p.1 p.2).2.1
  have hC2 : S.errorExponent Ch.scaleConstant CTv s0 ∈ divisibleValueGroup S.residueField := by
    unfold StrictHenselianSetting.errorExponent
    have := natCast_mul_mem_divisibleValueGroup habs (2 * S.dim); push_cast at this
    exact add_mem (add_mem hCG hCT) this
  intro N hN
  simp only [StrictHenselianSetting.baseChartExponents, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq] at hN
  rcases hN with (((((rfl | rfl | rfl | rfl) | ⟨p, rfl | rfl⟩) | ⟨i, rfl⟩) | hN) | hN) | hN
  · exact ⟨hCG, hC0⟩
  · exact ⟨hCT, hCT0⟩
  · exact ⟨habs, abs_nonneg _⟩
  · exact ⟨hM, hMpos.le⟩
  · exact ⟨(hCq _).1, (hCq _).2.1⟩
  · exact ⟨sub_mem (sub_mem hCT (hrho p)) (hCq _).1, by linarith [rho_add_le_CT Cq c p]⟩
  ·
    unfold StrictHenselianSetting.scaleExponent
    split_ifs with hi
    · have h2 : 2 * M ∈ divisibleValueGroup S.residueField := by rw [two_mul]; exact add_mem hM hM
      exact ⟨sub_mem h2 hM0G, by linarith⟩
    · have hpos : (S.blockPosition i : ℝ) ≤ S.dim := by
        by_cases hA : S.ExistsNonzeroParamResidue
        · rw [hS.blockPosition_eq_zero_of_existsNonzeroParamResidue hA i]; simp
        · have h1 := (hS.blockPosition_lt_and_injective_in_block hA i (not_lt.1 hi)).1
          have h2 : S.blockLength i ≤ S.dim := by
            unfold StrictHenselianSetting.blockLength
            exact (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast (h1.trans_le h2).le
      have hps : -((S.dim : ℝ) * |s0|) ≤ S.blockPosition i * s0 := by
        have a1 : (S.blockPosition i : ℝ) * (-|s0|) ≤ S.blockPosition i * s0 :=
          mul_le_mul_of_nonneg_left (neg_abs_le s0) (Nat.cast_nonneg _)
        have a2 : (S.blockPosition i : ℝ) * |s0| ≤ S.dim * |s0| := mul_le_mul_of_nonneg_right hpos (abs_nonneg _)
        linarith
      exact ⟨sub_mem (add_mem hM (natCast_mul_mem_divisibleValueGroup hs _)) hM0G, by linarith⟩
  ·
    obtain ⟨hA, hN⟩ := hN
    have heA := minParamResidueValuation_eq_eAToReal_of_existsNonzeroParamResidue hS hA
    have hr : S.minParamResidueValuation.toReal = eAToReal S := by rw [heA]; rfl
    rcases hN with ⟨l, hl, hne, rfl⟩ | rfl
    · rw [hr]
      refine ⟨sub_mem (addValReal_mem_divisibleValueGroup hS _) (eAToReal_mem_divisibleValueGroup hS), ?_⟩
      have := minParamResidueValuation_le_nu_El hl
      rw [heA, nu_eq_addValReal_of_ne_zero hne, EReal.coe_le_coe_iff] at this
      linarith
    · rw [hr]
      refine ⟨sub_mem (sub_mem (sub_mem hM (eAToReal_mem_divisibleValueGroup hS)) hCG) hCT, ?_⟩
      have := hMA hA
      rw [heA, ← EReal.coe_add, EReal.coe_lt_coe_iff] at this
      linarith
  ·
    obtain ⟨hB, hN⟩ := hN
    have hle := sZero_le_minSlope hS hD6 hγ hB
    rcases hN with ⟨i, hi, hne, rfl⟩ | ⟨l, hl, hne, rfl⟩ | rfl | ⟨hB1, hlt, rfl⟩
    · refine ⟨sub_mem (addValReal_mem_divisibleValueGroup hS _) hs, ?_⟩
      have := hle.trans (minSlope_le_nu_derivParamLogResidue hi hne)
      rw [nu_eq_addValReal_of_ne_zero hne, EReal.coe_le_coe_iff] at this
      linarith
    · have hq : (0 : ℝ) < (S.blockLength l : ℝ) - S.blockPosition l := by
        have := (hS.blockPosition_lt_and_injective_in_block hB l hl).1
        have : (S.blockPosition l : ℝ) < S.blockLength l := by exact_mod_cast this
        linarith
      have hmem : ((S.blockLength l : ℝ) - S.blockPosition l) * s0 ∈ divisibleValueGroup S.residueField := by
        have := ratCast_mul_mem_divisibleValueGroup hs ((S.blockLength l : ℚ) - S.blockPosition l); push_cast at this; exact this
      refine ⟨sub_mem (addValReal_mem_divisibleValueGroup hS _) hmem, ?_⟩
      have := hle.trans (minSlope_le_addValReal_alpha_div hl hne)
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hq] at this
      linarith
    · exact ⟨sub_mem (sub_mem hM hC2) hs, by linarith [hMB hB]⟩
    · have hT : S.minSlope ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨hG, heq⟩ := toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ (isTopOrMemGammaQ_minSlope hS) hT
      refine ⟨sub_mem (gammaAddValAStar_mem_divisibleValueGroup hS hγ) hG, ?_⟩
      rw [heq, EReal.coe_lt_coe_iff] at hlt
      linarith
  ·
    rcases hN with rfl | ⟨j, hne, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact ⟨sub_mem (sub_mem (sub_mem hM heabs) hCG) h1, by linarith⟩
    · refine ⟨sub_mem (addValReal_mem_divisibleValueGroup hS _) h1, ?_⟩
      have := hCh.idealGenerators_valuation.1 j
      unfold StrictHenselianSetting.residueValuation at this
      rw [nu_eq_addValReal_of_ne_zero hne, ← EReal.coe_one, EReal.coe_le_coe_iff] at this
      linarith
    · have hMx : (0 : ℝ) < Ch.monomialValuationBound := by exact_mod_cast hCh.monomialValuationBound_spec.1
      refine ⟨?_, div_nonneg (abs_nonneg _) hMx.le⟩
      have := ratCast_mul_mem_divisibleValueGroup (Local.Uniformization.abs_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup hS (S.frame.valueCoord i))) ((1 : ℚ) / Ch.monomialValuationBound)
      push_cast at this
      rw [div_eq_mul_inv, mul_comm]; simpa using this
    · have hMx : (0 : ℝ) < Ch.monomialValuationBound := by exact_mod_cast hCh.monomialValuationBound_spec.1
      refine ⟨sub_mem h1 (sum_mem fun i _ => ?_), ?_⟩
      · have := ratCast_mul_mem_divisibleValueGroup (Local.Uniformization.abs_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup hS (S.frame.valueCoord i))) ((1 : ℚ) / Ch.monomialValuationBound)
        push_cast at this
        rw [div_eq_mul_inv, mul_comm]; simpa using this
      · rw [← Finset.sum_div, sub_nonneg, div_le_one hMx]
        exact hCh.monomialValuationBound_spec.2.le

end Foliation.Curves.LocalToGlobal
