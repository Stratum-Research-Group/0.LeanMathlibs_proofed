import Foliation.Curves.LocalToGlobal.ChartVarsPolynomialRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

section Loc

variable (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
  {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)

noncomputable def chartVarsAevalToLocalization : MvPolynomial (ChartVarIndex S) (tLiftField S) →+* localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM) :=
  (toLocalizationAtPw hS (chartVarsAevalRange_le_Oc hS h7 hc hM)).comp (chartVarsAevalToRange S c M)

@[simp] theorem coe_chartVarsAevalToLocalization (p : MvPolynomial (ChartVarIndex S) (tLiftField S)) :
    ((chartVarsAevalToLocalization hS h7 hc hM p : localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM)) : E) = chartVarsAeval S c M p := rfl

include hL1 hReg in

theorem isLocalization_localizationAtPw_chartVarsAevalRange :
    @IsLocalization.AtPrime _ _ (localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM)) _ (chartVarsAevalToLocalization hS h7 hc hM).toAlgebra
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (ChartVarIndex S) (tLiftField S) →+* tLiftField S)) _ := by
  letI := (chartVarsAevalToLocalization hS h7 hc hM).toAlgebra
  have hinj : Function.Injective (chartVarsAeval S c M) := algebraicIndependent_chartVars_over_tLiftField hS hL1 h7 hReg hc hM
  rw [IsLocalization.AtPrime, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · have hy : MvPolynomial.constantCoeff (y : MvPolynomial (ChartVarIndex S) (tLiftField S)) ≠ 0 := y.2
    have hyP : chartVarsAeval S c M y ∉ S.positiveValuationSet := fun h => hy ((chartVarsAeval_mem_Pw_iff hS h7 hc hM _).1 h)
    have hy0 := ne_zero_of_not_Pw hS hyP
    have hinv : (chartVarsAeval S c M y)⁻¹ ∈ localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM) :=
      ⟨1, (chartVarsAevalRange S c M).one_mem, _, ⟨y, rfl⟩, hyP, by rw [one_div]; rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    show chartVarsAeval S c M y * (chartVarsAeval S c M y)⁻¹ = 1
    exact mul_inv_cancel₀ hy0
  · obtain ⟨a, ⟨P, hP⟩, b, ⟨Q, hQ⟩, hbP, hz⟩ := z.2
    have hQc : MvPolynomial.constantCoeff Q ≠ 0 := fun h =>
      hbP (by rw [← hQ]; exact (chartVarsAeval_mem_Pw_iff hS h7 hc hM Q).2 h)
    refine ⟨(P, ⟨Q, hQc⟩), Subtype.ext ?_⟩
    show (z : E) * chartVarsAeval S c M Q = chartVarsAeval S c M P
    change chartVarsAeval S c M P = a at hP
    change chartVarsAeval S c M Q = b at hQ
    rw [hz, hP, hQ, div_mul_cancel₀ _ (ne_zero_of_not_Pw hS hbP)]
  · have h' : chartVarsAeval S c M x = chartVarsAeval S c M y := congrArg Subtype.val h
    rw [hinj h']
    exact ⟨1, rfl⟩

include hL1 hReg in

theorem exists_isRegularLocalRing_localizationAtPw_chartVarsAevalRange :
    ∃ _ : IsRegularLocalRing (localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM)),
      IsIntegrallyClosed (localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM)) ∧
      maximalIdeal (localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM)) =
        Ideal.span ((chartVarsAevalToLocalization hS h7 hc hM) '' Set.range MvPolynomial.X) ∧
      ringKrullDim (localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM)) = (Nat.card (ChartVarIndex S) : WithBot ℕ∞) := by
  letI := (chartVarsAevalToLocalization hS h7 hc hM).toAlgebra
  haveI hL := isLocalization_localizationAtPw_chartVarsAevalRange hS hL1 h7 hReg hc hM
  set q := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (ChartVarIndex S) (tLiftField S) →+* tLiftField S) with hq
  haveI : UniqueFactorizationMonoid (MvPolynomial (ChartVarIndex S) (tLiftField S)) := MvPolynomial.uniqueFactorizationMonoid _
  haveI : IsIntegrallyClosed (MvPolynomial (ChartVarIndex S) (tLiftField S)) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hR : IsRegularLocalRing (Localization.AtPrime q) := IsRegularRing.isRegularLocalRing_localization q
  have hreg : IsRegularLocalRing (localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM)) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (localizationAtPw hS (chartVarsAevalRange S c M) _)).toRingEquiv
  refine ⟨hreg, ?_, ?_, ?_⟩
  · exact isIntegrallyClosed_of_isLocalization (localizationAtPw hS (chartVarsAevalRange S c M) _) q.primeCompl q.primeCompl_le_nonZeroDivisors
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q, hq, ker_constantCoeff_eq_span_X, Ideal.map_span]
    rfl
  · exact ringKrullDim_localization_ker_constantCoeff (tLiftField S) (ChartVarIndex S) _

end Loc

theorem chartPolynomialLocalization_eq_localizationAtPw (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartPolynomialLocalization c M = localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM) := by
  rw [chartPolynomialLocalization_eq_localizationAt_chartPolynomialRing, ← chartVarsAevalRange_eq_chartPolynomialRing hS c M]
  apply le_antisymm
  · exact Algebra.adjoin_le (fun z hz => hz)
  · intro z hz; exact Algebra.subset_adjoin hz

theorem natCard_chartVarIndex (S : StrictHenselianSetting k Ω E) : Nat.card (ChartVarIndex S) = S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  ring

theorem isRegularLocalRing_chartPolynomialLocalization_and_ringKrullDim (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsDomain (S.chartPolynomialLocalization c M) ∧ IsIntegrallyClosed (S.chartPolynomialLocalization c M) ∧
      ∃ _ : IsRegularLocalRing (S.chartPolynomialLocalization c M),
        Ideal.span {a : S.chartPolynomialLocalization c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
          ∃ i, (a : E) = S.scaledParam M i} = IsLocalRing.maximalIdeal (S.chartPolynomialLocalization c M) ∧
        ringKrullDim (S.chartPolynomialLocalization c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hreg, hic, hmax, hdim⟩ := exists_isRegularLocalRing_localizationAtPw_chartVarsAevalRange hS hL1 h7 hReg hc hM
  let e : S.chartPolynomialLocalization c M ≃ₐ[k] localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM) :=
    Subalgebra.equivOfEq _ _ (chartPolynomialLocalization_eq_localizationAtPw hS h7 hc hM)
  haveI hregP : IsRegularLocalRing (S.chartPolynomialLocalization c M) := IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv
  refine ⟨inferInstance, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv, hregP, ?_, ?_⟩
  · have h1 : IsLocalRing.maximalIdeal (S.chartPolynomialLocalization c M) =
        (IsLocalRing.maximalIdeal (localizationAtPw hS (chartVarsAevalRange S c M) (chartVarsAevalRange_le_Oc hS h7 hc hM))).map e.symm.toRingEquiv :=
      (IsLocalRing.map_ringEquiv_maximalIdeal e.symm.toRingEquiv).symm
    rw [h1, hmax, Ideal.map_span]
    congr 1
    ext a
    constructor
    · rintro (⟨i, hi⟩ | ⟨p, hp⟩ | ⟨i, hi⟩)
      · refine ⟨chartVarsAevalToLocalization hS h7 hc hM (MvPolynomial.X (.inl i)), ⟨_, ⟨_, rfl⟩, rfl⟩, Subtype.ext ?_⟩
        show chartVarsAeval S c M (MvPolynomial.X (.inl i)) = (a : E)
        rw [chartVarsAeval, MvPolynomial.aeval_X, hi]; rfl
      · refine ⟨chartVarsAevalToLocalization hS h7 hc hM (MvPolynomial.X (.inr (.inl p))), ⟨_, ⟨_, rfl⟩, rfl⟩, Subtype.ext ?_⟩
        show chartVarsAeval S c M (MvPolynomial.X (.inr (.inl p))) = (a : E)
        rw [chartVarsAeval, MvPolynomial.aeval_X, hp]; rfl
      · refine ⟨chartVarsAevalToLocalization hS h7 hc hM (MvPolynomial.X (.inr (.inr i))), ⟨_, ⟨_, rfl⟩, rfl⟩, Subtype.ext ?_⟩
        show chartVarsAeval S c M (MvPolynomial.X (.inr (.inr i))) = (a : E)
        rw [chartVarsAeval, MvPolynomial.aeval_X, hi]; rfl
    · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
      have hv : ((e.symm.toRingEquiv (chartVarsAevalToLocalization hS h7 hc hM (MvPolynomial.X v)) : S.chartPolynomialLocalization c M) : E) = chartVars S c M v := by
        show chartVarsAeval S c M (MvPolynomial.X v) = _
        rw [chartVarsAeval, MvPolynomial.aeval_X]
      rcases v with i | p | i
      · exact Or.inl ⟨i, hv⟩
      · exact Or.inr (Or.inl ⟨p, hv⟩)
      · exact Or.inr (Or.inr ⟨i, hv⟩)
  · rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hdim, natCard_chartVarIndex]

end Foliation.Curves.LocalToGlobal
