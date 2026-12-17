import Foliation.CodimOne.CurvesInputs.EvaluationImageHenselian
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
import Foliation.Curves.Local.Uniformization.ChartRingLocalIndEtale
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.Algebra.RegularLocalUFD
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EssentiallyEtaleKappaPrimeLocalization
import Foliation.CodimOne.CurvesInputs.KappaPrimeChartLocalization
import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Algebra

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.chartRing_union_range_omega_subset_Oc (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartRing c ∪ Set.range (S.scaledParam M) ⊆ S.valuationRingPreimage :=
  (Set.union_subset_union_left _ (rt_subset_Ov_of_isStdRg hS c hc)).trans (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM)

theorem _root_.Foliation.CodimOne.CurvesInputs.R_eq_henselisation_adjoin_omega (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.chartScaledHenselization c M = henselizationIn S.strictHenselization S.positiveValuationSet (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M) := by
  have hC1 := CodimOne.CurvesInputs.chartRing_union_range_omega_subset_Oc hS hc hM
  have hC2 := CodimOne.CurvesInputs.chartResidueOmegaGenerators_subset_Oc_of_isStdRg hS h7 hc hM
  obtain ⟨hA1, hAO1, hAH1⟩ := henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg hS hC1
  obtain ⟨hA2, hAO2, hAH2⟩ := henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg hS hC2
  apply le_antisymm
  · show henselizationIn S.strictHenselization S.positiveValuationSet (S.chartRing c ∪ Set.range (S.scaledParam M)) ≤ _
    refine sInf_le ⟨hAO2.trans (oc_le_strictHensel_of_isStdRg hS), ?_, hAH2⟩
    rintro x (hx | ⟨i, rfl⟩)
    · have hD := CodimOne.CurvesInputs.evalImageSubring_isDominatedHenselianSubring hS hAO2 hAH2
      have hA1D : (Local.Uniformization.chartResiduePolyRing c : Set Ω) ⊆ CodimOne.CurvesInputs.evalImageSubring hS (henselizationIn S.strictHenselization S.positiveValuationSet (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M)) := by
        refine Algebra.adjoin_le ?_
        rintro a ((ha | ⟨i, rfl⟩) | ⟨p, rfl⟩)
        · exact (CodimOne.CurvesInputs.mem_evalImageSubring hS _).2 ⟨S.residueEvalInv a, hA2 (Or.inl ⟨a, ha, rfl⟩), CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha),
            CodimOne.CurvesInputs.ev_up_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha)⟩
        · exact (CodimOne.CurvesInputs.mem_evalImageSubring hS _).2 ⟨S.chartMonomialCoord c i, hA2 (Or.inr ⟨.inl i, rfl⟩), (CodimOne.CurvesInputs.chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS h7 hc i).1,
            (CodimOne.CurvesInputs.chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS h7 hc i).2⟩
        · exact (CodimOne.CurvesInputs.mem_evalImageSubring hS _).2 ⟨S.residueEvalInv (c.normalizedCoord p), hA2 (Or.inr ⟨.inr (.inl p), rfl⟩), (CodimOne.CurvesInputs.up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg hS h7 hc p).1,
            (CodimOne.CurvesInputs.up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg hS h7 hc p).2⟩
      have hRJ := Local.Uniformization.R_le_of_isDominatedHenselianSubring c hD hA1D S.extendedTower.numBlocks hx.2
      obtain ⟨h, hH, hF, he⟩ := (CodimOne.CurvesInputs.mem_evalImageSubring hS _).1 hRJ
      have : x = h := ev_injOn_liftFieldAlgClosure_of_isStdRg hS x hx.1 h hF he.symm
      rw [this]; exact hH
    · exact hA2 (Or.inr ⟨.inr (.inr i), rfl⟩)
  · refine sInf_le ⟨hAO1.trans (oc_le_strictHensel_of_isStdRg hS), ?_, hAH1⟩
    rintro x (hx | ⟨v, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := hx
      refine hA1 (Or.inl ⟨CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha), ?_⟩)
      show S.residueEval (S.residueEvalInv a) ∈ c.stageRing S.extendedTower.numBlocks
      rw [CodimOne.CurvesInputs.ev_up_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha)]; exact CodimOne.CurvesInputs.mem_chartRing_top_of_mem_kap ha
    · rcases v with i | p | i
      · refine hA1 (Or.inl ⟨(CodimOne.CurvesInputs.chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS h7 hc i).1, ?_⟩)
        show S.residueEval (S.chartMonomialCoord c i) ∈ c.stageRing S.extendedTower.numBlocks
        rw [(CodimOne.CurvesInputs.chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS h7 hc i).2]
        exact CodimOne.CurvesInputs.chart_R_mono c (Nat.zero_le _) (Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩))
      · refine hA1 (Or.inl ⟨(CodimOne.CurvesInputs.up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg hS h7 hc p).1, ?_⟩)
        show S.residueEval (S.residueEvalInv (c.normalizedCoord p)) ∈ c.stageRing S.extendedTower.numBlocks
        rw [(CodimOne.CurvesInputs.up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg hS h7 hc p).2]
        exact CodimOne.CurvesInputs.chart_u_mem_topRing c p
      · exact hA1 (Or.inr ⟨i, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.chartPolynomialLocalization_le_R (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartPolynomialLocalization c M ≤ S.chartScaledHenselization c M := by
  rw [CodimOne.CurvesInputs.R_eq_henselisation_adjoin_omega hS h7 hc hM]
  exact (CodimOne.CurvesInputs.chartPolynomialLocalization_le_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM).trans (localizationAtPw_adjoin_le_henselizationIn_of_isStdRg hS (CodimOne.CurvesInputs.chartResidueOmegaGenerators_subset_Oc_of_isStdRg hS h7 hc hM))

theorem _root_.Foliation.CodimOne.CurvesInputs.R_localIndEtale_over_chartPolynomialLocalization (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hle : S.chartPolynomialLocalization c M ≤ S.chartScaledHenselization c M) :
    @LocalIndEtale (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra := by
  have hC2 := CodimOne.CurvesInputs.chartResidueOmegaGenerators_subset_Oc_of_isStdRg hS h7 hc hM
  have hN : IsIntegrallyClosed (localizationAtPw_of_isStdRg hS (Algebra.adjoin k (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M)) (adjoin_le_Oc_of_subset_of_isStdRg hS hC2)) :=
    CodimOne.CurvesInputs.isIntegrallyClosed_chartResidueOmegaLocalization_of_isStdRg hS hL1 h7 hReg hc hM
  have hQH := CodimOne.CurvesInputs.henselizationIn_localIndEtale_of_existsHenselizationOfNormalLocalDomain hS hEx hC2 hN
  letI iPQ : Algebra (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) :=
    (Subalgebra.inclusion (CodimOne.CurvesInputs.chartPolynomialLocalization_le_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM)).toRingHom.toAlgebra
  letI iQH : Algebra (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) (henselizationIn S.strictHenselization S.positiveValuationSet (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M)) := CodimOne.CurvesInputs.algebraLocalizedAdjoinHensIn hS hC2
  letI iPH : Algebra (S.chartPolynomialLocalization c M) (henselizationIn S.strictHenselization S.positiveValuationSet (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M)) :=
    ((algebraMap (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) (henselizationIn S.strictHenselization S.positiveValuationSet (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M))).comp
      (algebraMap (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM))).toAlgebra
  haveI : IsScalarTower (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) (henselizationIn S.strictHenselization S.positiveValuationSet (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hess := CodimOne.CurvesInputs.essentiallyEtale_chartResidueOmegaLocalization_of_isStdRg hS hL1 h7 hReg hc hM
  have hl : IsLocalHom (algebraMap (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM)) :=
    ⟨fun p hp => (isUnit_iff_norm_ev_eq_one_of_isStdRg hS (CodimOne.CurvesInputs.domLocB_chartPolynomialLocalization_of_isStdRg hS h7 hc hM) p).2
      ((isUnit_iff_norm_ev_eq_one_of_isStdRg hS (CodimOne.CurvesInputs.domLocB_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM) _).1 hp)⟩
  have hPH := Local.Uniformization.localIndEtale_comp essentiallyEtaleTrans hess hl hQH
  have heq := CodimOne.CurvesInputs.R_eq_henselisation_adjoin_omega hS h7 hc hM
  letI iPR : Algebra (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let e : henselizationIn S.strictHenselization S.positiveValuationSet (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M) ≃ₐ[S.chartPolynomialLocalization c M] S.chartScaledHenselization c M :=
    { toFun := fun x => ⟨x, by rw [heq]; exact x.2⟩
      invFun := fun x => ⟨x, by rw [← heq]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact Local.Uniformization.localIndEtale_of_algEquiv hPH e

theorem _root_.Foliation.CodimOne.CurvesInputs.R_isIntegrallyClosed (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) : IsIntegrallyClosed (S.chartScaledHenselization c M) := by
  obtain ⟨hreg, -⟩ := (hD5 c hc M hM).2.2.1
  obtain ⟨hdom, hufd⟩ := uniqueFactorization_of_isRegularLocalRing (S.chartScaledHenselization c M)
  haveI := hdom
  haveI : UniqueFactorizationMonoid (S.chartScaledHenselization c M) := hufd
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem _root_.Foliation.CodimOne.CurvesInputs.chartPolynomialLocalization_le_R_isIntegrallyClosed_localIndEtale (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) :
    ∃ hle : S.chartPolynomialLocalization c M ≤ S.chartScaledHenselization c M, IsIntegrallyClosed (S.chartScaledHenselization c M) ∧
      @LocalIndEtale (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra :=
  ⟨CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS h7 hc (fun i => (hM i).1), CodimOne.CurvesInputs.R_isIntegrallyClosed hD5 hc hM,
    CodimOne.CurvesInputs.R_localIndEtale_over_chartPolynomialLocalization hS hL1 h7 hReg hEx hc (fun i => (hM i).1) _⟩

end Foliation.Curves.LocalToGlobal
