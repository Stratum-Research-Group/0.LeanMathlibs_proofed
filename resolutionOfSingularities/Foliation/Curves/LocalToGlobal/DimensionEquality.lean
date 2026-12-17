import Foliation.Curves.LocalToGlobal.FractionFieldAlgebraic
import Foliation.Curves.LocalToGlobal.KummerCoverEssentiallyEtale
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Algebra.EssentiallyEtaleRegular
import Foliation.Algebra.InertiaFieldCriterion

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Algebra

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem isLocalInUnitBall_Stil (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsLocalInUnitBall S (S.chartInterKummer c M) := by
  obtain ⟨-, hRO, hRH⟩ := subset_henselizationIn_le_Oc_isHenselianLocalAt hS (chartRing_union_range_omega_subset_Oc hS hc hM)
  have hRD := isLocalInUnitBall_of_isHenselianLocalAt hS (hRO.trans (StrictHenselianSetting.Oc_le_Osh hS)) hRH
  refine ⟨fun x hx => hRO hx.1, fun h hh h1 => ⟨hRD.2 h hh.1 h1, ?_⟩⟩
  exact (S.kummerExtension c).inv_mem hh.2

theorem ringKrullDim_Stil_eq_ringKrullDim_chartPolynomialLocalization (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h1 : CoefficientFieldLifts S)
    (hL2 : ValuationRingPreimageHenselian S) (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) :
    ringKrullDim (S.chartInterKummer c (S.scaleExponent s0 M)) = ringKrullDim (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hMg : ∀ i, S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField := fun i => (hM i).1
  obtain ⟨hPdom, hPic, hPreg, hPspan, hPdim⟩ := isRegularLocalRing_chartPolynomialLocalization_and_ringKrullDim hS hL1 h7 hReg hc hMg
  obtain ⟨hPR, hRic, hRind⟩ := chartPolynomialLocalization_le_R_and_isIntegrallyClosed_and_localIndEtale hS hL1 h7 hReg hEx hD5 hc hM
  obtain ⟨hFK, hFalg⟩ := adjoin_chartPolynomialLocalization_subset_Ktil_and_isAlgebraic hS hL1 h1 h7 hReg hc hM
  haveI := hPdom; haveI := hPic; haveI := hPreg
  haveI : CharZero k := hS.charZero
  letI : Algebra ℚ (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) :=
    ((algebraMap k (S.chartPolynomialLocalization c (S.scaleExponent s0 M))).comp (algebraMap ℚ k)).toAlgebra
  letI := algebraToFractionField (S.chartPolynomialLocalization c (S.scaleExponent s0 M))
  haveI : IsScalarTower (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := isFractionRing_adjoin (S.chartPolynomialLocalization c (S.scaleExponent s0 M))
  obtain ⟨hH, hmax⟩ := henselRing_isHenselianLocalAt hD5 hc hM
  haveI hLR : IsLocalRing (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) := hH.toIsLocalRing
  haveI : IsIntegrallyClosed (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) := hRic
  have hR : LocalIndEtale (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) :=
    hRind
  have hFK' : ∀ x ∈ IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E), x ∈ S.kummerExtension c := fun x hx => hFK hx
  obtain ⟨tK, htK⟩ := hS.functionField_fg
  haveI : FiniteDimensional (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E))
      (intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK') := by
    haveI : Finite (↥((tK : Set E) ∪ kummerGenerators c)) :=
      ((Finset.finite_toSet tK).union (kummerGenerators_finite hS hc)).to_subtype
    refine finiteDimensional_of_le_adjoin_algebraic _ _ _ (fun z hz => mem_adjoin_union_kummerGenerators_of_mem_kummerExtension htK hz) (fun x hx => hFalg x ?_)
    rcases hx with hx | hx
    · exact mem_kummerExtension_of_mem_baseField c (htK ▸ IntermediateField.subset_adjoin _ _ hx)
    · exact IntermediateField.subset_adjoin _ _ hx
  have hKR : ∀ x ∈ intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK',
      ∃ a ∈ subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR,
      ∃ b ∈ subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR, b ≠ 0 ∧ x * b = a := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, e⟩ := ktil_subset_fractionSet hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hμ hx
    exact ⟨a, ha, b, hb, hb0, by rw [e]; field_simp⟩
  obtain ⟨-, -, -, -, -, hRegS, -, -, hFF⟩ :=
    Local.Uniformization.essentiallyEtale_inter_of_localIndEtale_of_inertiaField (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) hR
      (intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK') hKR
      faithfullyFlatLocalIndEtaleOverEssentiallyEtale essentiallyEtaleOverNormalIsNormal essentiallyEtaleOverRegularIsRegular unramifiedOverNormalIsEssentiallyEtale unramifiedIffLeInertiaField
  have hRegS' : IsRegularLocalRing (S.chartInterKummer c (S.scaleExponent s0 M)) :=
    isRegularLocalRing_inf_of_Stil (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c) _ hFK' hRegS
  have hFFS := faithfullyFlat_inf_of_Stil (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c) _ hFK' hFF

  obtain ⟨hRregR, hRspan, hRdim⟩ := (hD5 c hc (S.scaleExponent s0 M) hM).2.2.1
  letI iSR : Algebra (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) :=
    (Subalgebra.inclusion (inf_le_left : S.chartInterKummer c (S.scaleExponent s0 M) ≤ S.chartScaledHenselization c (S.scaleExponent s0 M))).toRingHom.toAlgebra
  haveI : Module.FaithfullyFlat (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) := hFFS
  haveI : IsLocalRing (S.chartInterKummer c (S.scaleExponent s0 M)) := hRegS'.toIsLocalRing
  haveI : IsLocalRing (S.chartScaledHenselization c (S.scaleExponent s0 M)) := hRregR.toIsLocalRing
  have hDS := isLocalInUnitBall_Stil hS hc hMg
  have hmS : ∀ a : S.chartInterKummer c (S.scaleExponent s0 M), a ∈ maximalIdeal (S.chartInterKummer c (S.scaleExponent s0 M)) ↔ (a : E) ∈ S.positiveValuationSet := by
    intro a
    have := mem_maximalIdeal_iff_norm_ev_lt_one hS hDS a
    rw [mem_maximalIdeal, mem_nonunits_iff] at this ⊢
    exact this
  have hmR : ∀ a : S.chartScaledHenselization c (S.scaleExponent s0 M), a ∈ maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) ↔ (a : E) ∈ S.positiveValuationSet := by
    intro a
    have := hmax a
    rw [mem_maximalIdeal, mem_nonunits_iff] at this ⊢
    exact this
  have hPS : S.chartPolynomialLocalization c (S.scaleExponent s0 M) ≤ S.chartInterKummer c (S.scaleExponent s0 M) := fun x hx => ⟨hPR hx, hFK (IntermediateField.subset_adjoin _ _ hx)⟩
  have hm' : (maximalIdeal (S.chartInterKummer c (S.scaleExponent s0 M))).map (algebraMap (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M))) =
      maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact (hmR _).2 ((hmS a).1 ha)
    · have e1 : maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) = Ideal.span {a : S.chartScaledHenselization c (S.scaleExponent s0 M) | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨
          (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨ ∃ i, (a : E) = S.scaledParam (S.scaleExponent s0 M) i} := hRspan.symm
      rw [e1, Ideal.span_le]
      intro a ha
      have hv : ∃ v, (a : E) = chartVars S c (S.scaleExponent s0 M) v := by
        rcases ha with ⟨i, hi⟩ | ⟨p, hp⟩ | ⟨i, hi⟩
        · exact ⟨.inl i, hi⟩
        · exact ⟨.inr (.inl p), hp⟩
        · exact ⟨.inr (.inr i), hi⟩
      obtain ⟨v, hv⟩ := hv
      have haS : (a : E) ∈ S.chartInterKummer c (S.scaleExponent s0 M) := by rw [hv]; exact hPS (chartVars_mem_chartPolynomialLocalization hS h7 hc hMg v)
      have haP : (a : E) ∈ S.positiveValuationSet := by rw [hv]; exact (chartVars_mem_Osh_and_norm_ev_lt_one hS h7 hc hMg v).2
      have : a = algebraMap (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) ⟨a, haS⟩ := Subtype.ext rfl
      rw [SetLike.mem_coe, this]
      exact Ideal.mem_map_of_mem _ ((hmS _).2 haP)
  have hbij := Local.Uniformization.cotangentBaseChangeMap_bijective (S := S.chartInterKummer c (S.scaleExponent s0 M)) (R := S.chartScaledHenselization c (S.scaleExponent s0 M)) hm'
  have hfr : Module.finrank (ResidueField (S.chartScaledHenselization c (S.scaleExponent s0 M))) (CotangentSpace (S.chartScaledHenselization c (S.scaleExponent s0 M))) =
      Module.finrank (ResidueField (S.chartInterKummer c (S.scaleExponent s0 M))) (CotangentSpace (S.chartInterKummer c (S.scaleExponent s0 M))) := by
    rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_baseChange]
  have hSf := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := S.chartInterKummer c (S.scaleExponent s0 M))).1 hRegS'
  have hRf := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := S.chartScaledHenselization c (S.scaleExponent s0 M))).1 hRregR
  rw [← hSf, ← hfr, hRf, hRdim, hPdim]

end Foliation.Curves.LocalToGlobal
