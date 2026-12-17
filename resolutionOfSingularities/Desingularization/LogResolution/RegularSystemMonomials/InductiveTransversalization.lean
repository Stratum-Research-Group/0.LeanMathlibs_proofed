import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SncBlowups.StableIdealSncNearClosure
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
universe u

theorem inductiveTransversalization_of_gluedTransversalization {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k)
    (hIc : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) (hN2 : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties k) (hSO : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hRE : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRestrictionToClosure k) (hRT : Desingularization.SemistableReduction.SingularLocusIdeals.ResolutionFrameOfCutStratum k) (hRS : Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack k)
    (hDS : Desingularization.SemistableReduction.SingularLocusIdeals.DeltaIdealStableGeneratedByMinors k) (hES : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel k) (hSG : Desingularization.SemistableReduction.SingularLocusIdeals.RestrictionGoodNearLocus k) (hGS : Desingularization.LogResolution.RegularSystemMonomials.GluedTransversalization k) (hSB : Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties k) (hCB : Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut k)
    (hMF : Desingularization.SemistableReduction.SingularLocusIdeals.MonomialIdealProperties k) : Desingularization.LogResolution.RegularSystemMonomials.InductiveTransversalization k := by
  intro A ξ r c m s E φ σ hS hs hm hsm
  
  have hξloc := (hB.spec_iff.1 (hV.pt A.F.var hS.mem).choose_spec.2.1).1
  obtain ⟨K', _, _, ρ, hρ⟩ := exists_isResidueMap hB ξ hξloc
  have hcut : ∀ R ∈ A.space, R ≤ ξ → 1 ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c :=
    fun R hR hle h1 => isCutOutByBoundary_of_cutWithBoundaryIdeals (hS.cut R hR hle h1)
  
  obtain ⟨F', c', pp', hres⟩ := hRE A ξ K' ρ φ r c hS.mem hρ hS.inv hS.phi hS.unit hcut hS.usnc
  have hφcoh : LogRegularModels.IsCoherentIdeal A.space φ := hS.phi.1.1.1
  let B : LocalizedFrame k := { K := K', j := A.j, F := F', c := c', pp := pp' }
  have hBsee : B.ExistsIdealSeeingOnRegion := hRT A K' F' c' pp' ξ ρ φ r c m s hres hφcoh hS.unit hcut hs hm hsm
  have hσrad : ∀ R ∈ A.space, φ R ⊆ LogRegularModels.radical R (σ R) := by
    intro R hR x hx
    exact mem_radical_of_mem (subset_of_isCoherentIdeal hV hI A.F.var hφcoh hR hx) (hS.le R hR hx)
  obtain ⟨hRS1, hRS2⟩ := hRS A K' F' c' ξ ρ φ hres hS.phi.1 hS.inv
  have hσ'st : c'.IsStable F'.X (restrictIdeal A.space ρ σ) := hRS1 σ hS.sig.1 hσrad
  obtain ⟨hSG1, hSG2⟩ := hSG A ξ r c E φ σ K' F' c' ρ hS hres
  have hσ'sp : IsStablePrincipal B (restrictIdeal A.space ρ σ) := ⟨hσ'st, fun R' hR' => (hSG1 R' hR').1⟩
  
  obtain ⟨J', hJ'st, hJ'pr, hJ'c⟩ : ∃ J' : LogRegularModels.IdealSheaf k K', c'.IsStable F'.X J' ∧
      (∀ R' ∈ F'.X, 1 ∉ restrictIdeal A.space ρ σ R' → IsPrincipalAt J' R') ∧
      (c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ J' = mulInvMinorsIdeal A.space ρ y ∧
        LogRegularModels.IsCoherentIdeal F'.X (mulInvMinorsIdeal A.space ρ y) ∧
        ∀ (O : Subalgebra k A.K), LogRegularModels.IsAffineChart O → LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
          IsGeneratedOn (LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y)
            (mulInvIdeal (LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) := by
    by_cases hc0 : c = 0
    · exact ⟨oneIdeal, isStable_oneIdeal hV hI hSB B, fun R' _ _ => isPrincipalAt_oneIdeal R', Or.inl hc0⟩
    · have hr0 : r = 0 := hS.rc.resolve_left hc0
      subst hr0
      obtain ⟨y, hy⟩ := exists_isMinimalGeneratingSystem_of_isCutOutByBoundary hB hV hCB A.F.var hS.mem hρ
        (hcut ξ hS.mem le_rfl hS.unit)
      obtain ⟨hDS1, hDS2⟩ := hDS A K' F' c' ξ ρ φ c y hres hφcoh hS.inv hy hcut
      refine ⟨_, hDS1, fun R' hR' h => absurd ((hSG1 R' hR').2 h).2 hc0, Or.inr ⟨y, hy, rfl, hDS1.1.1, hDS2⟩⟩
  
  obtain ⟨a, ha, hanbl, hamon⟩ := hES B J' (restrictIdeal A.space ρ σ) hBsee hJ'st hσ'sp
    (fun R' hR' h => ⟨((hSG1 R' hR').2 h).1, hJ'pr R' hR' h⟩)
  
  set a₁ := integralClosureIdeal a with ha₁
  have ha₁st : c'.IsStable F'.X a₁ := ((hSB B).2.1 a ha).1
  have hnbl : LogRegularModels.normalizedBlowup F'.X a₁ = LogRegularModels.normalizedBlowup F'.X a :=
    hN2.icl F'.var (hIc.idl ha.1.1) ha.1.1 (fun R _ => (hIc.span (R := R) (I := a R)).2.2.2)
  have ha₁snc : ∀ T ∈ LogRegularModels.normalizedBlowup F'.X a₁,
      LogRegularModels.IsRegularWithNormalCrossings (LogRegularModels.pullback F'.X F'.π) T := by
    rw [hnbl]; exact fun T hT => (hanbl T hT).1
  obtain ⟨s', d, e, hfin⟩ := hGS A ξ r c E φ σ K' F' c' ρ a₁ hS hres ha₁st.1 ha₁snc (by
    rcases hJ'c with hc0 | ⟨y, hy, rfl, hycoh, hygen⟩
    · exact Or.inl hc0
    · refine Or.inr ⟨y, hy, ?_, hycoh, hygen⟩
      rw [hnbl]; exact fun T hT => (hanbl T hT).2)
  
  have hops := hSO K' A.j F' c'
  have hπs := (hops.2 _ _ hops.1 hops.1).2.2 s'
  have ha₁d := (hops.2 _ _ ha₁st ha₁st).2.2 d
  have hJ''st := (hops.2 _ _ hπs ha₁d).2.1
  obtain ⟨hPst, hPss, hPcl⟩ := hRS2 _ hJ''st
  set P := preimageIdeal A.space ρ (integralClosureIdeal (mulIdeal (powIdeal F'.π s') (powIdeal a₁ d))) with hPdef
  have hPcoh : LogRegularModels.IsCoherentIdeal A.space P := hPst.1.1
  have hPcos : LogRegularModels.IsCosupportedIn A.space P A.F.π := by
    intro R hR
    have h := hPst.1.2.2 R hR
    rwa [hI.pull_self A.F.var A.F.idl hR] at h
  have hclcoh : LogRegularModels.IsCoherentIdeal A.space (closureIdeal ξ) :=
    (hI.closure A.F.var hS.mem hS.ne).1
  have hYcoh : LogRegularModels.IsCoherentIdeal A.space
      (addIdeal (mulIdeal (powIdeal P e) (closureIdeal ξ)) (powIdeal P (e + 2 * e))) :=
    (hI.ops (hI.ops ((hI.ops hPcoh hPcoh).2.2.1 e) hclcoh).1 ((hI.ops hPcoh hPcoh).2.2.1 (e + 2 * e))).2.1
  have hEYcoh := isCoherentIdeal_add_sum hV hI A.F.var E (fun i => (hS.E_st i).1.1.1) hYcoh
  set J := weightedBlowupIdeal P (sumIdeal E) (closureIdeal ξ) e (2 * e) with hJdef
  have hJcoh : LogRegularModels.IsCoherentIdeal A.space J := (hI.ops hPcoh hEYcoh).1
  have hJcos : LogRegularModels.IsCosupportedIn A.space J A.F.π :=
    isCosupportedIn_weightedBlowupIdeal hV hI A.F.var e (2 * e) hPcoh hPcos hclcoh hEYcoh
  have hSSP := hSB A
  have sops := hSSP.2.2.2.2.1
  have hEss : IsStrictlyStable A.c (sumIdeal E) := hSSP.2.2.2.2.2.1 r E (fun i => hSSP.2.2.1 _ (hS.E_st i))
  have hJss : IsStrictlyStable A.c J :=
    (sops _ _ hPss (sops _ _ hEss (sops _ _ (sops _ _ ((sops _ _ hPss hPss).2.2 e) hS.inv).1
      ((sops _ _ hPss hPss).2.2 (e + 2 * e))).2.1).2.1).1
  have hJst : A.IsStable J := hSSP.1 J hJcoh hJcos hJss
  have hone : ∀ R ∈ A.space, 1 ∈ φ R → 1 ∈ J R := fun R hR h1 =>
    one_mem_weightedBlowupIdeal e (2 * e)
      (one_mem_of_one_mem_radical (spanIn_eq_self_of_isCoherentIdeal hV hI A.F.var hPcoh hR) ((hPcl R hR).2 h1))
  have hout : ∀ R ∈ A.space, ¬R ≤ ξ → 1 ∈ J R := fun R hR hle =>
    one_mem_weightedBlowupIdeal e (2 * e) ((hPcl R hR).1 ⟨R.one_mem, fun h => absurd h hle⟩)
  refine ⟨J, hJst, hone, fun R hR hle => (hfin R hR hle).1, fun hr0 R hR hle => (hfin R hR hle).2 hr0, hout, ?_⟩
  
  intro R hR hσφ
  have hπsub : A.F.π R ⊆ R := subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR
  have hJsub : J R ⊆ R := subset_of_isCoherentIdeal hV hI A.F.var hJcoh hR
  have hJspan := spanIn_eq_self_of_isCoherentIdeal hV hI A.F.var hJcoh hR
  by_cases h1φ : 1 ∈ φ R
  · exact isMonomialIdeal_of_one_mem hπsub hJsub hJspan (hone R hR h1φ)
  by_cases hle : R ≤ ξ
  swap
  · exact isMonomialIdeal_of_one_mem hπsub hJsub hJspan (hout R hR hle)
  have h1σ : 1 ∉ σ R := fun h => h1φ (hσφ h)
  obtain ⟨hRX, hclmon, hEmon, hσπ, hpre⟩ := hSG2 R hR hle h1σ
  have hσπ' := hσπ hσφ
  have mops' := (hMF B).2.2.2.1 _ hRX
  have hπadm : F'.IsAdmissibleIdeal F'.X F'.π := hops.1.1
  have hπmon : LogRegularModels.IsMonomialIdeal F'.π F'.π (residueImage ρ R) :=
    (hMF B).2.2.2.2.1 F'.π hπadm _ hRX (pp' _ hRX)
  have ha₁mon : LogRegularModels.IsMonomialIdeal F'.π a₁ (residueImage ρ R) := hamon _ hRX hσπ'
  have hJ''mon := (mops' _ _ ((mops' _ _ hπmon hπmon).2.2 s') ((mops' _ _ ha₁mon ha₁mon).2.2 d)).1
  have hlr : LogRegularModels.IsLogRegular F'.π (residueImage ρ R) := by
    by_cases h : 1 ∈ restrictIdeal A.space ρ σ (residueImage ρ R)
    · exact F'.reg _ hRX (hσπ' h)
    · exact ((hSG1 _ hRX).2 h).1
  have hclmon' := ((hMF B).2.2.1 _ hJ''st.1 _ hRX hlr hJ''mon).1
  have hPmon : LogRegularModels.IsMonomialIdeal A.F.π P R := hpre _ (hIc.idl hJ''st.1.1) hclmon'
  have mops := (hMF A).2.2.2.1 R hR
  exact (mops _ _ hPmon (mops _ _ hEmon (mops _ _ (mops _ _ ((mops _ _ hPmon hPmon).2.2 e) hclmon).1
    ((mops _ _ hPmon hPmon).2.2 (e + 2 * e))).2.1).2.1).1

end Desingularization.LogResolution.RegularSystemMonomials
