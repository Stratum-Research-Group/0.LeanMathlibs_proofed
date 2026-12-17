import Foliation.Curves.LocalToGlobal.LocalToGlobalMissingLinks
import Foliation.Curves.Local.Uniformization.DescentRequirements
import Foliation.Curves.LocalToGlobal.TowerDerivationChartExponent
import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates
import Foliation.Curves.Local.Derivations.ValueGroup

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem valueGroupAndRankBounds_of_isStandard (hS : S.IsStandard) : ValueGroupAndRankBounds S.residueField S.frame := valueGroupAndRankBounds S.residueField S.frame hS.frame_standard

theorem addValReal_zero_eq_zero : addValReal (0 : Ω) = 0 := by simp [addValReal]

theorem addValReal_mem_divisibleValueGroup (hS : S.IsStandard) (h : Ω) : addValReal h ∈ divisibleValueGroup S.residueField := by
  by_cases h0 : h = 0
  · rw [h0, addValReal_zero_eq_zero]; exact zero_mem _
  · exact (valueGroupAndRankBounds_of_isStandard hS).1 h h0

theorem nu_eq_addValReal_of_ne_zero {a : Ω} (h : a ≠ 0) : addVal a = (addValReal a : EReal) := by
  simp [addVal, h, addValReal]

theorem nu_zero_eq_top : addVal (0 : Ω) = ⊤ := by simp [addVal]

theorem ratCast_mul_mem_divisibleValueGroup {x : ℝ} (hx : x ∈ divisibleValueGroup S.residueField) (q : ℚ) : (q : ℝ) * x ∈ divisibleValueGroup S.residueField := by
  have := Submodule.smul_mem (divisibleValueGroup S.residueField) q hx
  rwa [Rat.smul_def] at this

theorem natCast_mul_mem_divisibleValueGroup {x : ℝ} (hx : x ∈ divisibleValueGroup S.residueField) (n : ℕ) : (n : ℝ) * x ∈ divisibleValueGroup S.residueField := by
  have := ratCast_mul_mem_divisibleValueGroup hx (n : ℚ); simpa using this

theorem one_mem_divisibleValueGroup_of_choices {Ch : ExpansionChoices S} (hS : S.IsStandard) (hCh : Ch.IsValid) : (1 : ℝ) ∈ divisibleValueGroup S.residueField := by
  obtain ⟨j, hj⟩ := hCh.idealGenerators_valuation.2
  unfold StrictHenselianSetting.residueValuation at hj
  by_cases h0 : S.residueEval (Ch.idealGenerators j) = 0
  · rw [h0, nu_zero_eq_top] at hj
    exact absurd hj (by rw [← EReal.coe_one]; exact EReal.top_ne_coe 1)
  · rw [nu_eq_addValReal_of_ne_zero h0] at hj
    have : addValReal (S.residueEval (Ch.idealGenerators j)) = 1 := by exact_mod_cast hj
    rw [← this]; exact addValReal_mem_divisibleValueGroup hS _

def IsTopOrMemGammaQ (S : StrictHenselianSetting k Ω E) (x : EReal) : Prop := x = ⊤ ∨ ∃ r ∈ divisibleValueGroup S.residueField, x = (r : EReal)

theorem isTopOrMemGammaQ_min {x y : EReal} (hx : IsTopOrMemGammaQ S x) (hy : IsTopOrMemGammaQ S y) : IsTopOrMemGammaQ S (min x y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact hx
  · rw [min_eq_right h]; exact hy

theorem isTopOrMemGammaQ_iInf {ι : Type*} [Finite ι] (f : ι → EReal) (hf : ∀ i, IsTopOrMemGammaQ S (f i)) :
    IsTopOrMemGammaQ S (⨅ i, f i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · left; simp
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := f)
    rw [← hi]; exact hf i

theorem isTopOrMemGammaQ_nu (hS : S.IsStandard) (a : Ω) : IsTopOrMemGammaQ S (addVal a) := by
  by_cases h : a = 0
  · left; rw [h, nu_zero_eq_top]
  · right; exact ⟨_, addValReal_mem_divisibleValueGroup hS a, nu_eq_addValReal_of_ne_zero h⟩

theorem ne_bot_of_isTopOrMemGammaQ {x : EReal} (hx : IsTopOrMemGammaQ S x) : x ≠ ⊥ := by
  rcases hx with rfl | ⟨r, -, rfl⟩
  · exact top_ne_bot
  · exact EReal.coe_ne_bot r

theorem toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ {x : EReal} (hx : IsTopOrMemGammaQ S x) (ht : x ≠ ⊤) :
    x.toReal ∈ divisibleValueGroup S.residueField ∧ x = (x.toReal : EReal) := by
  rcases hx with rfl | ⟨r, hr, rfl⟩
  · exact absurd rfl ht
  · simpa using hr

theorem isTopOrMemGammaQ_connectionSlope (hS : S.IsStandard) : IsTopOrMemGammaQ S S.connectionSlope := by
  unfold StrictHenselianSetting.connectionSlope
  refine isTopOrMemGammaQ_iInf _ fun l => ?_
  split_ifs with h
  · right
    refine ⟨_, ?_, rfl⟩
    have e : addValReal (S.connectionCoeff l) / ((S.blockLength l : ℝ) - S.blockPosition l) =
        (((1 : ℚ) / ((S.blockLength l : ℚ) - S.blockPosition l) : ℚ) : ℝ) * addValReal (S.connectionCoeff l) := by
      push_cast; ring
    rw [e]; exact ratCast_mul_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup hS _) _
  · left; rfl

theorem isTopOrMemGammaQ_minSlope (hS : S.IsStandard) : IsTopOrMemGammaQ S S.minSlope := by
  unfold StrictHenselianSetting.minSlope
  refine isTopOrMemGammaQ_min (isTopOrMemGammaQ_connectionSlope hS) (isTopOrMemGammaQ_iInf _ fun i => ?_)
  split_ifs with h
  · exact isTopOrMemGammaQ_nu hS _
  · left; rfl

theorem isTopOrMemGammaQ_minParamResidueValuation (hS : S.IsStandard) : IsTopOrMemGammaQ S S.minParamResidueValuation := by
  unfold StrictHenselianSetting.minParamResidueValuation
  refine isTopOrMemGammaQ_iInf _ fun l => ?_
  split_ifs with h
  · exact isTopOrMemGammaQ_nu hS _
  · left; rfl

theorem minParamResidueValuation_le_nu_El {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) : S.minParamResidueValuation ≤ addVal (S.derivParamResidue l) := by
  unfold StrictHenselianSetting.minParamResidueValuation
  exact iInf_le_of_le l (by rw [if_pos hl])

theorem minSlope_le_nu_derivParamLogResidue {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) (h0 : S.derivParamLogResidue i ≠ 0) :
    S.minSlope ≤ addVal (S.derivParamLogResidue i) := by
  unfold StrictHenselianSetting.minSlope
  exact (min_le_right _ _).trans (iInf_le_of_le i (by rw [if_pos ⟨hi, h0⟩]))

theorem minSlope_le_addValReal_alpha_div {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) (h0 : S.connectionCoeff l ≠ 0) :
    S.minSlope ≤ ((addValReal (S.connectionCoeff l) / ((S.blockLength l : ℝ) - S.blockPosition l) : ℝ) : EReal) := by
  unfold StrictHenselianSetting.minSlope StrictHenselianSetting.connectionSlope
  exact (min_le_left _ _).trans (iInf_le_of_le l (by rw [if_pos ⟨hl, h0⟩]))

open Classical in

noncomputable def eAToReal (S : StrictHenselianSetting k Ω E) : ℝ := if S.ExistsNonzeroParamResidue then S.minParamResidueValuation.toReal else 0

theorem eAToReal_mem_divisibleValueGroup (hS : S.IsStandard) : eAToReal S ∈ divisibleValueGroup S.residueField := by
  unfold eAToReal
  split_ifs with hA
  · obtain ⟨l, hl, hne⟩ := hA
    have hlt : S.minParamResidueValuation ≠ ⊤ := ne_top_of_le_ne_top (by rw [nu_eq_addValReal_of_ne_zero hne]; exact EReal.coe_ne_top _) (minParamResidueValuation_le_nu_El hl)
    exact (toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ (isTopOrMemGammaQ_minParamResidueValuation hS) hlt).1
  · exact zero_mem _

theorem minParamResidueValuation_eq_eAToReal_of_existsNonzeroParamResidue (hS : S.IsStandard) (hA : S.ExistsNonzeroParamResidue) : S.minParamResidueValuation = (eAToReal S : EReal) := by
  obtain ⟨l, hl, hne⟩ := hA
  have hlt : S.minParamResidueValuation ≠ ⊤ := ne_top_of_le_ne_top (by rw [nu_eq_addValReal_of_ne_zero hne]; exact EReal.coe_ne_top _) (minParamResidueValuation_le_nu_El hl)
  unfold eAToReal; rw [if_pos ⟨l, hl, hne⟩]
  exact (toReal_mem_divisibleValueGroup_of_isTopOrMemGammaQ (isTopOrMemGammaQ_minParamResidueValuation hS) hlt).2

theorem derivationToFun_mem_Ka (τ : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) (a : Ω) : derivationToFun τ a ∈ algClosureInCompletion S.residueField := by
  unfold derivationToFun; split_ifs with h
  · exact (τ ⟨a, h⟩).2
  · exact zero_mem _

theorem aS_mem_Ka (hS : S.IsStandard) : S.residueDerivationLeadingCoeff ∈ algClosureInCompletion S.residueField := by
  unfold StrictHenselianSetting.residueDerivationLeadingCoeff maxFrameCoeff
  split_ifs with h
  · generalize maxFrameCoeffIndex S.frame S.residueDerivation _ = e
    rcases e with i | j
    · exact div_mem (derivationToFun_mem_Ka _ _) (le_relAlgClosure _ (hS.frame_standard.2.valueCoord_mem i))
    · exact derivationToFun_mem_Ka _ _
  · exact one_mem _

theorem mem_Osharp_of_mem_A (hS : S.IsStandard) {a : E} (ha : a ∈ S.affineRing) : a ∈ S.kummerNormalization := by
  have haO : a ∈ S.localRing := by
    have : (a : E) ∈ (S.localRing : Set E) := by
      rw [hS.localRing_eq]
      refine ⟨⟨a, ha⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one _).1 hS.centrePrime_isPrime.ne_top
    exact this
  have haK : a ∈ S.functionField := hS.affineRing_le ha
  have : (a : E) ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    exact ⟨(IntermediateField.adjoin S.functionField _).algebraMap_mem ⟨a, haK⟩,
      isIntegral_algebraMap (R := S.localRing) (x := (⟨a, haO⟩ : S.localRing))⟩
  exact this

theorem ev_mem_Ka_of_mem_Osharp (hS : S.IsStandard) {h : E} (hh : h ∈ S.kummerNormalization) : S.residueEval h ∈ algClosureInCompletion S.residueField :=
  hS.residueEval_mem h (hS.kummerNormalization_le hh)

theorem ai_mem_Osh (hS : S.IsStandard) {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) : S.derivParamLogCoeff i ∈ S.strictHenselization := by
  obtain ⟨g, hg, hgeq⟩ := hS.normalizedDerivation_logarithmic i hi
  unfold StrictHenselianSetting.derivParamLogCoeff; rw [hgeq]
  by_cases hn : S.regularParams i = 0
  · rw [hn]; simp
  · rw [mul_div_cancel_left₀ g hn]; exact hS.kummerNormalization_le hg

noncomputable def monomialUnitCandidates (Ch : ExpansionChoices S) : Finset E := by
  classical exact {Ch.boundaryUnit} ∪ Finset.univ.image Ch.idealGenerators ∪ Finset.univ.image Ch.paramIntegralityFactor ∪ Ch.coordNumDen

noncomputable def monomialUnitListEv (Ch : ExpansionChoices S) : Finset Ω := by
  classical exact
  Finset.univ.image S.derivParamLogResidue ∪ Finset.univ.image S.derivParamResidue ∪
    Finset.univ.image (fun q : Fin S.dim × Fin S.dim => S.residueEval (Ch.derivParamExpansionBlock q.1 q.2)) ∪ Finset.univ.image S.connectionCoeff ∪
    (monomialUnitCandidates Ch).image S.residueEval ∪ {S.residueDerivationLeadingCoeff}

noncomputable def monomialUnitList (Ch : ExpansionChoices S) : Finset Ω := by
  classical exact (monomialUnitListEv Ch).filter (fun h => h ≠ 0 ∧ h ∈ algClosureInCompletion S.residueField)

theorem mem_monomialUnitList_of_mem_monomialUnitList (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) {h : Ω} (hh : h ∈ S.monomialUnitList Ch)
    (h0 : h ≠ 0) : h ∈ monomialUnitList Ch := by
  classical
  unfold monomialUnitList
  rw [Finset.mem_filter]
  simp only [StrictHenselianSetting.monomialUnitList, Set.mem_setOf_eq] at hh
  rcases hh with ⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, l', -, -, rfl⟩ | ⟨-, l, -, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨by simp [monomialUnitListEv], h0, hS.residueEval_mem _ (ai_mem_Osh hS hi)⟩
  · refine ⟨by simp [monomialUnitListEv], h0, ev_mem_Ka_of_mem_Osharp hS (hS.normalizedDerivation_mem _ (hS.regularParams_mem l))⟩
  · refine ⟨?_, h0, hS.residueEval_mem _ (hCh.coeffs_mem.2.2.2.2 l l').1⟩
    simp only [monomialUnitListEv, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(l, l'), rfl⟩)))
  · refine ⟨by simp [monomialUnitListEv], h0, le_relAlgClosure _ (hS.connectionCoeff_mem l)⟩
  · have hsF : s ∈ monomialUnitCandidates Ch ∧ s ∈ S.kummerNormalization := by
      simp only [ExpansionChoices.residueNormalizedElements, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_range,
        Finset.mem_coe] at hs
      rcases hs with ((rfl | ⟨j, rfl, -⟩) | ⟨i, rfl⟩) | hs
      · exact ⟨by simp [monomialUnitCandidates], hCh.boundaryEquation_eq_unit_mul.2.2.1⟩
      · exact ⟨by simp [monomialUnitCandidates], mem_Osharp_of_mem_A hS (hCh.idealGenerators_mem j)⟩
      · exact ⟨by simp [monomialUnitCandidates], mem_Osharp_of_mem_A hS (hCh.paramIntegralityFactor_spec i).1⟩
      · exact ⟨by simp [monomialUnitCandidates, hs], mem_Osharp_of_mem_A hS (hCh.coordNumDen_spec.1 hs)⟩
    refine ⟨?_, h0, ev_mem_Ka_of_mem_Osharp hS hsF.2⟩
    simp only [monomialUnitListEv, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨s, hsF.1, rfl⟩)
  · refine ⟨by simp [monomialUnitListEv], h0, aS_mem_Ka hS⟩

noncomputable def derivationValueBound (S : StrictHenselianSetting k Ω E) (a : Ω) : ℝ := ∑ p : S.CoordIndex, max 0 (-addValReal (derivationToFun (S.coordDerivation p) a))

theorem max_zero_neg_addValReal_mem_divisibleValueGroup (hS : S.IsStandard) (h : Ω) : max 0 (-addValReal h) ∈ divisibleValueGroup S.residueField := by
  rcases le_total 0 (-addValReal h) with h1 | h1
  · rw [max_eq_right h1]; exact neg_mem (addValReal_mem_divisibleValueGroup hS h)
  · rw [max_eq_left h1]; exact zero_mem _

theorem isCentreBoundAdmissible_derivationValueBound (hS : S.IsStandard) : S.IsCentreBoundAdmissible (derivationValueBound S) := by
  intro a
  refine ⟨sum_mem fun p _ => max_zero_neg_addValReal_mem_divisibleValueGroup hS _, Finset.sum_nonneg fun p _ => le_max_left _ _, fun p' _ => ?_⟩
  calc -addValReal (derivationToFun (S.coordDerivation p') a) ≤ max 0 (-addValReal (derivationToFun (S.coordDerivation p') a)) := le_max_right _ _
    _ ≤ derivationValueBound S a := Finset.single_le_sum (f := fun p => max 0 (-addValReal (derivationToFun (S.coordDerivation p) a)))
        (fun p _ => le_max_left _ _) (Finset.mem_univ p')

end Foliation.Curves.LocalToGlobal
