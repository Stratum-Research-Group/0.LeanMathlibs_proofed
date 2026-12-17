import Foliation.Curves.LocalToGlobal.LiftedDerivations
import Foliation.Curves.Local.Derivations.PerturbationMonomialHypothesis

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

section Osharp

variable (hS : S.IsStandard)
include hS

theorem mem_K_of_mem_O {h : E} (hh : h ∈ S.localRing) : h ∈ S.functionField := by
  have : h ∈ (S.localRing : Set E) := hh
  rw [hS.localRing_eq] at this
  obtain ⟨a, b, -, rfl⟩ := this
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem mem_Osharp_of_mem_O {h : E} (hh : h ∈ S.localRing) : h ∈ S.kummerNormalization := by
  have : h ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    refine ⟨(IntermediateField.adjoin S.functionField _).algebraMap_mem (⟨h, mem_K_of_mem_O hS hh⟩ : S.functionField), ?_⟩
    exact (isIntegral_algebraMap (R := S.localRing) (A := E) (x := ⟨h, hh⟩))
  exact this

theorem residueCoordLift_mem_O (p : S.CoordIndex) : S.residueCoordLift p ∈ S.localRing := by
  obtain ⟨a, b, -, hb, he⟩ := hS.residueCoordLift_fraction p
  have : S.residueCoordLift p ∈ (S.localRing : Set E) := by rw [hS.localRing_eq]; exact ⟨a, b, hb, he⟩
  exact this

theorem lx_ne_zero_and_inv_mem_O (i : Fin S.frame.valueRank) : S.monomialCoordLift i ≠ 0 ∧ (S.monomialCoordLift i)⁻¹ ∈ S.localRing := by
  have hO : S.monomialCoordLift i ∈ S.localRing := residueCoordLift_mem_O hS (.inl i)
  have hres : S.residueMap (S.monomialCoordLift i) = S.frame.valueCoord i := hS.residueMap_residueCoordLift (.inl i)
  have hne : S.residueMap (S.monomialCoordLift i) ≠ 0 := by rw [hres]; exact hS.frame_standard.2.valueCoord_ne_zero i
  have h := (hS.residueMap_eq_zero_iff _ hO).not.1 hne
  simp only [not_or, not_not] at h
  exact h

theorem normalizedDerivation_mem_Osharp {h : E} (hh : h ∈ S.kummerNormalization) : S.normalizedDerivation h ∈ S.kummerNormalization := hS.normalizedDerivation_mem h hh

theorem fp_mem_Osharp (p : S.CoordIndex) : S.derivCoordCoeff p ∈ S.kummerNormalization := by
  rcases p with i | j | p
  · show S.normalizedDerivation (S.monomialCoordLift i) / S.monomialCoordLift i ∈ S.kummerNormalization
    rw [div_eq_mul_inv]
    exact S.kummerNormalization.mul_mem (hS.normalizedDerivation_mem _ (mem_Osharp_of_mem_O hS (residueCoordLift_mem_O hS (.inl i))))
      (mem_Osharp_of_mem_O hS (lx_ne_zero_and_inv_mem_O hS i).2)
  · exact hS.normalizedDerivation_mem _ (mem_Osharp_of_mem_O hS (residueCoordLift_mem_O hS (.inr (.inl j))))
  · exact hS.normalizedDerivation_mem _ (mem_Osharp_of_mem_O hS (residueCoordLift_mem_O hS (.inr (.inr p))))

theorem el_mem_Osharp (l : Fin S.dim) : S.derivParam l ∈ S.kummerNormalization := hS.normalizedDerivation_mem _ (hS.regularParams_mem l)

theorem ai_mem_Osharp {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) : S.derivParamLogCoeff i ∈ S.kummerNormalization := by
  obtain ⟨g, hg, hgi⟩ := hS.normalizedDerivation_logarithmic i hi
  show S.normalizedDerivation (S.regularParams i) / S.regularParams i ∈ S.kummerNormalization
  by_cases h0 : S.regularParams i = 0
  · rw [h0, div_zero]; exact S.kummerNormalization.zero_mem
  · rw [hgi, mul_div_cancel_left₀ _ h0]; exact hg

theorem ev_fp_mem_residueField (p : S.CoordIndex) : S.residueEval (S.derivCoordCoeff p) ∈ S.residueField := hS.residueEval_mem_residueField _ (fp_mem_Osharp hS p)

theorem El_mem_residueField (l : Fin S.dim) : S.derivParamResidue l ∈ S.residueField := hS.residueEval_mem_residueField _ (el_mem_Osharp hS l)

theorem derivParamLogResidue_mem_residueField {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) : S.derivParamLogResidue i ∈ S.residueField := hS.residueEval_mem_residueField _ (ai_mem_Osharp hS hi)

end Osharp

theorem mem_Ka_of_mem_residueField {a : Ω} (ha : a ∈ S.residueField) : a ∈ algClosureInCompletion S.residueField := by
  show a ∈ (algebraicClosure S.residueField Ω).restrictScalars k
  exact (algebraicClosure S.residueField Ω).algebraMap_mem ⟨a, ha⟩

theorem addValReal_mem_divisibleValueGroup' {a : Ω} (ha : a ∈ S.residueField) (h0 : a ≠ 0) : addValReal a ∈ divisibleValueGroup S.residueField :=
  Submodule.subset_span ⟨a, ⟨ha, h0⟩, rfl⟩

theorem nu_eq_coe_addValReal {a : Ω} (h0 : a ≠ 0) : addVal a = (addValReal a : EReal) := by
  unfold addVal addValReal; rw [if_neg h0]

theorem minParamResidueValuation_attained (hA : S.ExistsNonzeroParamResidue) :
    ∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.derivParamResidue l ≠ 0 ∧ S.minParamResidueValuation = addVal (S.derivParamResidue l) ∧
      ∀ l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) → S.minParamResidueValuation ≤ addVal (S.derivParamResidue l') := by
  classical
  obtain ⟨l1, hl1, hE1⟩ := hA
  have : Nonempty (Fin S.dim) := ⟨l1⟩
  set f : Fin S.dim → EReal := fun l => if S.numRoots ≤ (l : ℕ) then addVal (S.derivParamResidue l) else ⊤ with hf
  obtain ⟨l0, hl0⟩ := exists_eq_ciInf_of_finite (f := f)
  have hEA : S.minParamResidueValuation = f l0 := by rw [StrictHenselianSetting.minParamResidueValuation, ← hl0]
  have hle : f l0 ≤ f l1 := by rw [hl0]; exact ciInf_le (Finite.bddBelow_range f) l1
  have hf1 : f l1 = addVal (S.derivParamResidue l1) := by simp [hf, hl1]
  have hlt : f l1 < ⊤ := by rw [hf1, nu_eq_coe_addValReal hE1]; exact EReal.coe_lt_top _
  have hl0r : S.numRoots ≤ (l0 : ℕ) := by
    by_contra h
    have : f l0 = ⊤ := by simp [hf, h]
    rw [this] at hle; exact absurd hle (not_le.2 hlt)
  have hf0 : f l0 = addVal (S.derivParamResidue l0) := by simp [hf, hl0r]
  have hE0 : S.derivParamResidue l0 ≠ 0 := by
    intro h0
    have : f l0 = ⊤ := by rw [hf0, h0]; unfold addVal; simp
    rw [this] at hle; exact absurd hle (not_le.2 hlt)
  refine ⟨l0, hl0r, hE0, by rw [hEA, hf0], fun l' hl' => ?_⟩
  rw [hEA, hl0]
  have := ciInf_le (Finite.bddBelow_range f) l'
  simpa [hf, hl'] using this

theorem minSlope_attained {s0 : ℝ} (hs : (s0 : EReal) = S.minSlope) :
    (∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ S.derivParamLogResidue i ≠ 0 ∧ addValReal (S.derivParamLogResidue i) = s0) ∨
    (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.connectionCoeff l ≠ 0 ∧ addValReal (S.connectionCoeff l) / ((S.blockLength l : ℝ) - S.blockPosition l) = s0) := by
  classical
  unfold StrictHenselianSetting.minSlope at hs
  rcases min_choice S.connectionSlope (⨅ i : Fin S.dim, if (i : ℕ) < S.numRoots ∧ S.derivParamLogResidue i ≠ 0 then addVal (S.derivParamLogResidue i) else ⊤)
    with h | h <;> rw [h] at hs
  · right
    unfold StrictHenselianSetting.connectionSlope at hs
    set f : Fin S.dim → EReal := fun l => if S.numRoots ≤ (l : ℕ) ∧ S.connectionCoeff l ≠ 0 then
      ((addValReal (S.connectionCoeff l) / ((S.blockLength l : ℝ) - S.blockPosition l) : ℝ) : EReal) else ⊤ with hf
    by_cases hne : Nonempty (Fin S.dim)
    · obtain ⟨l0, hl0⟩ := exists_eq_ciInf_of_finite (f := f)
      rw [← hl0] at hs
      by_cases hc : S.numRoots ≤ (l0 : ℕ) ∧ S.connectionCoeff l0 ≠ 0
      · refine ⟨l0, hc.1, hc.2, ?_⟩
        simp only [hf, if_pos hc] at hs
        exact (EReal.coe_eq_coe_iff.1 hs).symm
      · simp only [hf, if_neg hc] at hs; exact absurd hs (EReal.coe_ne_top _)
    · rw [not_nonempty_iff] at hne
      rw [iInf_of_empty] at hs; exact absurd hs (EReal.coe_ne_top _)
  · left
    set g : Fin S.dim → EReal := fun i => if (i : ℕ) < S.numRoots ∧ S.derivParamLogResidue i ≠ 0 then addVal (S.derivParamLogResidue i) else ⊤ with hg
    by_cases hne : Nonempty (Fin S.dim)
    · obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := g)
      rw [← hi0] at hs
      by_cases hc : (i0 : ℕ) < S.numRoots ∧ S.derivParamLogResidue i0 ≠ 0
      · refine ⟨i0, hc.1, hc.2, ?_⟩
        simp only [hg, if_pos hc, nu_eq_coe_addValReal hc.2] at hs
        exact (EReal.coe_eq_coe_iff.1 hs).symm
      · simp only [hg, if_neg hc] at hs; exact absurd hs (EReal.coe_ne_top _)
    · rw [not_nonempty_iff] at hne
      rw [iInf_of_empty] at hs; exact absurd hs (EReal.coe_ne_top _)

section UpAlg

variable (hS : S.IsStandard) (h1 : CoefficientFieldLifts S)
include hS h1

theorem up_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEvalInv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using up_zero h1 hS
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      up_add h1 hS (hf a (Finset.mem_insert_self a s))
        ((algClosureInCompletion S.residueField).sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem up_prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (∏ i ∈ s, f i) = ∏ i ∈ s, S.residueEvalInv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using up_one h1 hS
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      up_mul h1 hS (hf a (Finset.mem_insert_self a s))
        ((algClosureInCompletion S.residueField).prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem up_pow {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (n : ℕ) : S.residueEvalInv (a ^ n) = S.residueEvalInv a ^ n := by
  induction n with
  | zero => simpa using up_one h1 hS
  | succ n ih =>
    have hn : a ^ n ∈ algClosureInCompletion S.residueField := pow_mem ha n
    have e := up_mul h1 hS hn ha
    rw [pow_succ, e, ih, pow_succ]

theorem up_zpow {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (n : ℤ) : S.residueEvalInv (a ^ n) = S.residueEvalInv a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using up_pow hS h1 ha m
  · have hm : a ^ m ∈ algClosureInCompletion S.residueField := pow_mem ha m
    have e := up_inv h1 hS hm
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, e, up_pow hS h1 ha m]

end UpAlg

theorem mem_divisibleValueGroup_of_mem_Lat {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ c.lattice) : γ ∈ divisibleValueGroup S.residueField := by
  have hle : c.lattice ≤ (divisibleValueGroup S.residueField).toAddSubgroup := by
    unfold TowerChart.lattice BaseChart.lattice
    exact (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
  exact hle hγ

section Mono

variable (hS : S.IsStandard) (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (h1 : CoefficientFieldLifts S)
include hS hL7 hc h1

theorem xp_mem_R_zero (i : Fin S.frame.valueRank) : c.monomial i ∈ c.stageRing 0 := Local.Derivations.subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)

theorem xp_mem_Ka (i : Fin S.frame.valueRank) : c.monomial i ∈ algClosureInCompletion S.residueField :=
  mem_Ka_of_mem_R hS hL7 hc (Nat.zero_le _) (xp_mem_R_zero hS hL7 hc h1 i)

theorem xp_ne_zero (i : Fin S.frame.valueRank) : c.monomial i ≠ 0 :=
  xpow_ne_zero hS (mem_divisibleValueGroup_of_mem_Lat hc (AddSubgroup.subset_closure ⟨i, rfl⟩))

theorem exists_X_eq_chartMonomialCoord_monomial_of_mem_Lat {N : ℝ} (hN : N ∈ c.lattice) : ∃ e : Fin S.frame.valueRank → ℤ, S.liftedMonomial N = ∏ i, S.chartMonomialCoord c i ^ e i := by
  obtain ⟨e, he⟩ := BaseChart.xpow_eq_prod_xp_zpow_of_mem_Lat (Fr_isMonomialFrame hS) hc.isBaseChart hN
  refine ⟨e, ?_⟩
  unfold StrictHenselianSetting.liftedMonomial
  rw [he, up_prod hS h1 _ _ fun i _ => zpow_mem (xp_mem_Ka hS hL7 hc h1 i) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [up_zpow hS h1 (xp_mem_Ka hS hL7 hc h1 i)]; rfl

theorem exists_X_eq_sum_chartMonomialCoord_mul_of_mem_Lat (hL5 : BlockRingHenselisationOverHenselianBase S.residueField S.frame) (hD5 : BaseMonomialMembership S.residueField S.frame) {N : ℝ} (hN : N ∈ c.lattice)
    (hN0 : S.frame.valuePow N ∈ c.stageRing 0) (hpos : 0 < N) (M : Fin S.dim → ℝ) :
    ∃ a : Fin S.frame.valueRank → E, (∀ j, a j ∈ S.chartScaledHenselization c M) ∧ S.liftedMonomial N = ∑ j, S.chartMonomialCoord c j * a j := by
  have hG := mem_divisibleValueGroup_of_mem_Lat hc hN
  have hmax : S.frame.valuePow N ∈ normLtOneInSubalgebra (c.stageRing S.extendedTower.numBlocks) :=
    ⟨mem_R_J_of_mem_R hS hL7 hc (Nat.zero_le _) hN0, norm_xpow_lt_one hS hG hpos⟩
  obtain ⟨g, hg, hxg⟩ := monomialsOfMaxIdealInCoordIdeal hS.frame_standard hL5 hL7 hD5 S.extendedTower (isTower_T' hS) c hc N hN hmax
  refine ⟨fun j => S.residueEvalInv (g j), fun j => up_mem_R hS hL7 hc h1 le_rfl (hg j) M, ?_⟩
  have hgK : ∀ j, g j ∈ algClosureInCompletion S.residueField := fun j => (mem_Ka_and_norm_le_one_of_mem_R_J hS hL7 hc (hg j)).1
  unfold StrictHenselianSetting.liftedMonomial
  rw [hxg, up_sum hS h1 _ _ fun j _ => (algClosureInCompletion S.residueField).mul_mem (xp_mem_Ka hS hL7 hc h1 j) (hgK j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [up_mul h1 hS (xp_mem_Ka hS hL7 hc h1 j) (hgK j)]; rfl

end Mono

end Foliation.Curves.LocalToGlobal
