import Foliation.Curves.LocalToGlobal.ChartRingHenselisation
import Foliation.Curves.LocalToGlobal.HenselizationLocalIndEtaleOverLocalization
import Foliation.Curves.Local.Uniformization.ChartRingLocalIndEtale
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.Algebra.RegularLocalUFD

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Algebra

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem chartRing_union_range_omega_subset_Oc (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartRing c ∪ Set.range (S.scaledParam M) ⊆ S.valuationRingPreimage :=
  (Set.union_subset_union_left _ (chartRing_subset_Ov hS c hc)).trans (Ov_union_range_omega_subset_Oc hS hM)

theorem R_eq_henselizationIn_kapChartGenerators (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.chartScaledHenselization c M = henselizationIn S.strictHenselization S.positiveValuationSet (kapChartGenerators hS h7 hc M) := by
  have hC1 := chartRing_union_range_omega_subset_Oc hS hc hM
  have hC2 := kapChartGenerators_subset_Oc hS h7 hc hM
  obtain ⟨hA1, hAO1, hAH1⟩ := subset_henselizationIn_le_Oc_isHenselianLocalAt hS hC1
  obtain ⟨hA2, hAO2, hAH2⟩ := subset_henselizationIn_le_Oc_isHenselianLocalAt hS hC2
  apply le_antisymm
  · show henselizationIn S.strictHenselization S.positiveValuationSet (S.chartRing c ∪ Set.range (S.scaledParam M)) ≤ _
    refine sInf_le ⟨hAO2.trans (StrictHenselianSetting.Oc_le_Osh hS), ?_, hAH2⟩
    rintro x (hx | ⟨i, rfl⟩)
    · have hD := isDominatedHenselianSubring_evImageInterFTa hS hAO2 hAH2
      have hA1D : (Local.Uniformization.chartResiduePolyRing c : Set Ω) ⊆ evImageInterFTa hS (henselizationIn S.strictHenselization S.positiveValuationSet (kapChartGenerators hS h7 hc M)) := by
        refine Algebra.adjoin_le ?_
        rintro a ((ha | ⟨i, rfl⟩) | ⟨p, rfl⟩)
        · exact (mem_evImageInterFTa hS _).2 ⟨S.residueEvalInv a, hA2 (Or.inl ⟨a, ha, rfl⟩), up_mem_FTaField hS (mem_Ka_of_mem_kap hS h7 hc ha),
            ev_up_of_mem_Ka hS (mem_Ka_of_mem_kap hS h7 hc ha)⟩
        · exact (mem_evImageInterFTa hS _).2 ⟨S.chartMonomialCoord c i, hA2 (Or.inr ⟨.inl i, rfl⟩), (chartMonomialCoord_mem_liftFieldAlgClosure_and_ev hS h7 hc i).1,
            (chartMonomialCoord_mem_liftFieldAlgClosure_and_ev hS h7 hc i).2⟩
        · exact (mem_evImageInterFTa hS _).2 ⟨S.residueEvalInv (c.normalizedCoord p), hA2 (Or.inr ⟨.inr (.inl p), rfl⟩), (up_chartU_mem_liftFieldAlgClosure_and_ev hS h7 hc p).1,
            (up_chartU_mem_liftFieldAlgClosure_and_ev hS h7 hc p).2⟩
      have hRJ := Local.Uniformization.R_le_of_isDominatedHenselianSubring c hD hA1D S.extendedTower.numBlocks hx.2
      obtain ⟨h, hH, hF, he⟩ := (mem_evImageInterFTa hS _).1 hRJ
      have : x = h := ev_injOn_liftFieldAlgClosure hS x hx.1 h hF he.symm
      rw [this]; exact hH
    · exact hA2 (Or.inr ⟨.inr (.inr i), rfl⟩)
  · refine sInf_le ⟨hAO1.trans (StrictHenselianSetting.Oc_le_Osh hS), ?_, hAH1⟩
    rintro x (hx | ⟨v, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := hx
      refine hA1 (Or.inl ⟨up_mem_FTaField hS (mem_Ka_of_mem_kap hS h7 hc ha), ?_⟩)
      show S.residueEval (S.residueEvalInv a) ∈ c.stageRing S.extendedTower.numBlocks
      rw [ev_up_of_mem_Ka hS (mem_Ka_of_mem_kap hS h7 hc ha)]; exact mem_chartRing_of_mem_kap ha
    · rcases v with i | p | i
      · refine hA1 (Or.inl ⟨(chartMonomialCoord_mem_liftFieldAlgClosure_and_ev hS h7 hc i).1, ?_⟩)
        show S.residueEval (S.chartMonomialCoord c i) ∈ c.stageRing S.extendedTower.numBlocks
        rw [(chartMonomialCoord_mem_liftFieldAlgClosure_and_ev hS h7 hc i).2]
        exact towerRing_mono c (Nat.zero_le _) (Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩))
      · refine hA1 (Or.inl ⟨(up_chartU_mem_liftFieldAlgClosure_and_ev hS h7 hc p).1, ?_⟩)
        show S.residueEval (S.residueEvalInv (c.normalizedCoord p)) ∈ c.stageRing S.extendedTower.numBlocks
        rw [(up_chartU_mem_liftFieldAlgClosure_and_ev hS h7 hc p).2]
        exact towerCoord_mem_towerRing_top c p
      · exact hA1 (Or.inr ⟨i, rfl⟩)

theorem chartPolynomialLocalization_le_R (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartPolynomialLocalization c M ≤ S.chartScaledHenselization c M := by
  rw [R_eq_henselizationIn_kapChartGenerators hS h7 hc hM]
  exact (chartPolynomialLocalization_le_kapChartLocalRing hS h7 hc hM).trans (localizationAtPw_adjoin_le_henselizationIn hS (kapChartGenerators_subset_Oc hS h7 hc hM))

theorem R_localIndEtale_over_chartPolynomialLocalization (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hle : S.chartPolynomialLocalization c M ≤ S.chartScaledHenselization c M) :
    @LocalIndEtale (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra := by
  have hC2 := kapChartGenerators_subset_Oc hS h7 hc hM
  have hN : IsIntegrallyClosed (localizationAtPw hS (Algebra.adjoin k (kapChartGenerators hS h7 hc M)) (adjoin_le_Oc hS hC2)) :=
    isIntegrallyClosed_kapChartLocalRing hS hL1 h7 hReg hc hM
  have hQH := henselizationIn_localIndEtale_localizationAtPw hS hEx hC2 hN
  letI iPQ : Algebra (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) :=
    (Subalgebra.inclusion (chartPolynomialLocalization_le_kapChartLocalRing hS h7 hc hM)).toRingHom.toAlgebra
  letI iQH : Algebra (kapChartLocalRing hS h7 hc hM) (henselizationIn S.strictHenselization S.positiveValuationSet (kapChartGenerators hS h7 hc M)) := algebraLocalizationToHenselization hS hC2
  letI iPH : Algebra (S.chartPolynomialLocalization c M) (henselizationIn S.strictHenselization S.positiveValuationSet (kapChartGenerators hS h7 hc M)) :=
    ((algebraMap (kapChartLocalRing hS h7 hc hM) (henselizationIn S.strictHenselization S.positiveValuationSet (kapChartGenerators hS h7 hc M))).comp
      (algebraMap (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM))).toAlgebra
  haveI : IsScalarTower (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) (henselizationIn S.strictHenselization S.positiveValuationSet (kapChartGenerators hS h7 hc M)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hess := isEssentiallyEtale_kapChartLocalRing hS hL1 h7 hReg hc hM
  have hl : IsLocalHom (algebraMap (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM)) :=
    ⟨fun p hp => (isUnit_iff_norm_ev_eq_one hS (isLocalInUnitBall_chartPolynomialLocalization hS h7 hc hM) p).2
      ((isUnit_iff_norm_ev_eq_one hS (isLocalInUnitBall_kapChartLocalRing hS h7 hc hM) _).1 hp)⟩
  have hPH := Local.Uniformization.localIndEtale_comp essentiallyEtaleTrans hess hl hQH
  have heq := R_eq_henselizationIn_kapChartGenerators hS h7 hc hM
  letI iPR : Algebra (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let e : henselizationIn S.strictHenselization S.positiveValuationSet (kapChartGenerators hS h7 hc M) ≃ₐ[S.chartPolynomialLocalization c M] S.chartScaledHenselization c M :=
    { toFun := fun x => ⟨x, by rw [heq]; exact x.2⟩
      invFun := fun x => ⟨x, by rw [← heq]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact Local.Uniformization.localIndEtale_of_algEquiv hPH e

theorem R_isIntegrallyClosed (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) : IsIntegrallyClosed (S.chartScaledHenselization c M) := by
  obtain ⟨hreg, -⟩ := (hD5 c hc M hM).2.2.1
  obtain ⟨hdom, hufd⟩ := uniqueFactorization_of_isRegularLocalRing (S.chartScaledHenselization c M)
  haveI := hdom
  haveI : UniqueFactorizationMonoid (S.chartScaledHenselization c M) := hufd
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem chartPolynomialLocalization_le_R_and_isIntegrallyClosed_and_localIndEtale (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) :
    ∃ hle : S.chartPolynomialLocalization c M ≤ S.chartScaledHenselization c M, IsIntegrallyClosed (S.chartScaledHenselization c M) ∧
      @LocalIndEtale (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra :=
  ⟨chartPolynomialLocalization_le_R hS h7 hc (fun i => (hM i).1), R_isIntegrallyClosed hD5 hc hM,
    R_localIndEtale_over_chartPolynomialLocalization hS hL1 h7 hReg hEx hc (fun i => (hM i).1) _⟩

end Foliation.Curves.LocalToGlobal
