import Foliation.Curves.Local.BoundedCase.GoodChartUnbounded

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem intermediateField_le_ka (K : IntermediateField k Ω) : K ≤ algClosureInCompletion K := by
  intro z hz
  show z ∈ (algebraicClosure K Ω).restrictScalars k
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : K)

theorem nu_eq_neg_log_norm {a : Ω} (h : a ≠ 0) : addVal a = ((-Real.log ‖a‖ : ℝ) : EReal) := by
  simp [addVal, h]

theorem nu_zero_eq_top : addVal (0 : Ω) = ⊤ := by simp [addVal]

theorem phiL0_eq_zero_or_top_of_isNormalised {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (hN : IsNormalised F D) :
    phiBaseField F D = 0 ∨ phiBaseField F D = ⊤ := by
  unfold phiBaseField
  rcases hN with h | ⟨hle, e0, he0⟩
  · right
    have h' : ∀ e, frameCoeffs F D e = 0 := h
    simp only [h', nu_zero_eq_top, iInf_top]
  · left
    have hge : ∀ e, (0 : EReal) ≤ addVal (frameCoeffs F D e) := by
      intro e
      by_cases h0 : frameCoeffs F D e = 0
      · rw [h0, nu_zero_eq_top]; exact le_top
      · rw [nu_eq_neg_log_norm h0]
        have hpos : 0 < ‖frameCoeffs F D e‖ := norm_pos_iff.mpr h0
        have : Real.log ‖frameCoeffs F D e‖ ≤ 0 := Real.log_nonpos hpos.le (hle e)
        exact_mod_cast (by linarith : (0 : ℝ) ≤ -Real.log ‖frameCoeffs F D e‖)
    apply le_antisymm
    · have h0 : frameCoeffs F D e0 ≠ 0 := by
        intro h; rw [h, norm_zero] at he0; exact zero_ne_one he0
      refine (iInf_le _ e0).trans ?_
      rw [nu_eq_neg_log_norm h0, he0, Real.log_one, neg_zero]
      rfl
    · exact le_iInf hge

theorem frameCoeffsOfDerivation_continuousExtension_eq_frameCoeffs (hF : F.IsMonomialFrame) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}
    (hagree : ∀ a : algClosureInCompletion K, continuousExtension D a = ((D a : algClosureInCompletion K) : Ω)) : frameCoeffsOfDerivation F (continuousExtension D) = frameCoeffs F D := by
  classical
  funext e
  rcases e with i | j
  · have hx : F.valueCoord i ∈ algClosureInCompletion K := intermediateField_le_ka K (hF.valueCoord_mem i)
    simp only [frameCoeffsOfDerivation, frameCoeffs, derivationToFun, dif_pos hx]
    exact congrArg (· / F.valueCoord i) (hagree ⟨F.valueCoord i, hx⟩)
  · have ht : F.residueCoord j ∈ algClosureInCompletion K := intermediateField_le_ka K (hF.residueCoord_mem j)
    simp only [frameCoeffsOfDerivation, frameCoeffs, derivationToFun, dif_pos ht]
    exact hagree ⟨F.residueCoord j, ht⟩

theorem phi_ne_top_of_ne_zero {θ : Derivation k Ω Ω} (hθ : θ ≠ 0) : derivationOrder θ ≠ ⊤ := by
  have : ∃ a, θ a ≠ 0 := by
    by_contra h
    push Not at h
    exact hθ (Derivation.ext h)
  obtain ⟨a, ha⟩ := this
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (map_zero θ)
  intro htop
  have hle : derivationOrder θ ≤ addVal (θ a) - addVal a := iInf₂_le a ha0
  rw [htop, nu_eq_neg_log_norm ha, nu_eq_neg_log_norm ha0] at hle
  exact absurd (top_le_iff.mp hle) (by rw [← EReal.coe_sub]; exact EReal.coe_ne_top _)

theorem continuousExtension_ne_zero {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (hD : RestrictsToNonzeroDerivation K D)
    (hagree : ∀ a : algClosureInCompletion K, continuousExtension D a = ((D a : algClosureInCompletion K) : Ω)) : continuousExtension D ≠ 0 := by
  obtain ⟨a, -, ha⟩ := hD.exists_apply_ne_zero
  intro h
  apply ha
  have := hagree a
  rw [h, Derivation.zero_apply] at this
  exact Subtype.ext this.symm

theorem exists_isAdapted_of_isBoundedDerivation (hstd : IsStandardFramedSetup K F) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (hD : RestrictsToNonzeroDerivation K D)
    (hN : IsNormalised F D) (hB : IsBoundedDerivation D) (hL7 : ContinuousExtensionOfBounded K F) (hL2 : PhiBaseFieldEqInfFrameCoeffs K F) (hD8 : AdaptedTowerExists K F) :
    ∃ A : AdaptedTowerData F (continuousExtension D), IsAdaptedTower A := by
  obtain ⟨hDD, hagree, hKhat⟩ := hL7 hstd D hD hB
  have hne := continuousExtension_ne_zero hD hagree
  refine hD8 hstd (continuousExtension D) hDD hne hKhat ?_
  intro heq
  have h2 := hL2 hstd (continuousExtension D) hDD hne hKhat
  rw [frameCoeffsOfDerivation_continuousExtension_eq_frameCoeffs hstd.2 hagree] at h2
  have h2' : derivationOrderOn (frameFieldAlgClosure F) (fun h => continuousExtension D h) = phiBaseField F D := h2
  rcases phiL0_eq_zero_or_top_of_isNormalised hN with h0 | htop
  · rw [← heq, h2', h0]
  · exact absurd (by rw [← heq, h2', htop]) (phi_ne_top_of_ne_zero hne)

theorem derivationOrderOn_eq_top_of_forall_eq_zero (L : IntermediateField k Ω) (f : L → Ω) (hf : ∀ h, f h = 0) :
    derivationOrderOn L f = ⊤ := by
  unfold derivationOrderOn
  refine top_le_iff.mp (le_iInf fun h => le_iInf fun hh => ?_)
  have hh' : (h : Ω) ≠ 0 := fun e => hh (Subtype.ext e)
  rw [hf h, nu_zero_eq_top, nu_eq_neg_log_norm hh', EReal.top_sub_coe]

theorem goodChartExists_of_top_eq_ka (hstd : IsStandardFramedSetup K F) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (hD : RestrictsToNonzeroDerivation K D)
    (hB : IsBoundedDerivation D) (hL7 : ContinuousExtensionOfBounded K F) (hT : ExistsGoodChartOfAdaptedTower K F) (A : AdaptedTowerData F (continuousExtension D))
    (hA : IsAdaptedTower A) (htop : A.tower.stageField F A.tower.numBlocks = algClosureInCompletion K) : GoodChartExists K F D := by
  obtain ⟨-, hagree, -⟩ := hL7 hstd D hD hB
  refine ⟨A.tower, 0, Fin.elim0, A.tower, ⟨A.isMaxThick, A.elem_mem, fun l => l.elim0, fun _ => rfl,
    fun h => absurd h (lt_irrefl 0), A.isMaxThick.1, htop⟩, ?_⟩
  intro Q hQ hg
  let Dsh : Derivation k A.topField A.topField := scaledDerivation htop 1 (one_mem _) D
  have hphi : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => continuousExtension D h - (Dsh h : Ω)) := by
    rw [derivationOrderOn_eq_top_of_forall_eq_zero]
    · exact le_top
    · intro h
      have hh : (h : Ω) ∈ algClosureInCompletion K := htop ▸ h.2
      rw [scaledDerivation_apply, one_mul, show (h : Ω) = ((⟨h, hh⟩ : algClosureInCompletion K) : Ω) from rfl, hagree]
      classical
      simp only [derivationToFun, dif_pos hh, sub_self]
  obtain ⟨R, hR, γ, hγ, hγL, -, -, hmeet, ⟨V, hV, hgood⟩, -⟩ :=
    hT hstd (continuousExtension D) A hA Dsh hphi 1 one_pos Q hQ hg
  refine ⟨R, hR, γ, hγ, hγL, hmeet, V, fun h => ?_, hgood⟩
  rw [hV h, scaledDerivation_apply, one_mul]

end Foliation.Curves.Local.BoundedCase
