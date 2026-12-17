import Desingularization.SemistableReduction.SncBlowups.StableIdealSncNearClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StarredIdeal
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableIdealSncNearClosure {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hN2 : NormalizedBlowupProperties k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hRE : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k) (hCutStratumFrame : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ResolutionFrameOfCutStratum k) (hRS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableIdealsRestrictAndPullBack k)
    (hDS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.DeltaIdealStableGeneratedByMinors k) (hES : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel k) (hSG : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.RestrictionGoodNearLocus k) (hGS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncOfFiniteCoverBlowup k) (hStrictlyStable : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hCB : ConsequencesOfCut k)
    (hMonomialIdealProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure k := by
  intro A ξ r c m s E φ σ hS hs hcod hsm
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  obtain ⟨affineChart, hA0, hξA0, -⟩ := hV.pt hX hS.mem
  have hξloc : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξA0).1
  obtain ⟨K', _, _, ρ, hρ⟩ := exists_isResidueMap hB ξ hξloc
  have hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c :=
    fun R hR hRξ h1 => isCutOutByBoundary_of_cutWithBoundaryIdeals (hS.cut R hR hRξ h1)
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hS.phi.1.1.1
  have hσI : Desingularization.LogRegularModels.IsCoherentIdeal A.space σ := hS.sig.1.1.1
  obtain ⟨F', c', pp, hres⟩ := hRE A ξ K' ρ φ r c hS.mem hρ hS.inv hS.phi hS.unit hcut hS.usnc
  let B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := ⟨K', A.j, F', c', pp⟩
  have hBE : B.ExistsIdealSeeingOnRegion := hCutStratumFrame A K' F' c' pp ξ ρ φ r c m s hres hφI hS.unit hcut hs hcod hsm
  have hRS' := hRS A K' F' c' ξ ρ φ hres hS.phi.1 hS.inv
  have hσst : B.IsStable (restrictIdeal A.space ρ σ) := hRS'.1 σ hS.sig.1 fun R hR f hf =>
    mem_radical_of_mem (subset_of_isCoherentIdeal hV hI hX hσI hR (hS.le R hR hf)) (hS.le R hR hf)
  have hSG' := hSG A ξ r c E φ σ K' F' c' ρ hS hres
  have hσP : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal B (restrictIdeal A.space ρ σ) := ⟨hσst, fun R hR => (hSG'.1 R hR).1⟩
  obtain ⟨J', hJ'st, hJ'P, hJ'd⟩ : ∃ J', B.IsStable J' ∧ (c = 0 → ∀ R ∈ B.space, IsPrincipalAt J' R) ∧
      (c ≠ 0 → ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ J' = mulInvMinorsIdeal A.space ρ y ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space →
        O ≤ ξ → IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y)
          (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) := by
    by_cases hc : c = 0
    · exact ⟨oneIdeal, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isStable_oneIdeal hV hI hStrictlyStable B, fun _ R _ => isPrincipalAt_oneIdeal R, fun h => absurd hc h⟩
    · have hr : r = 0 := hS.rc.resolve_left hc
      subst hr
      obtain ⟨y, hy⟩ := exists_isMinimalGeneratingSystem_of_isCutOutByBoundary hB hV hCB hX hS.mem hρ (hcut ξ hS.mem le_rfl hS.unit)
      have hd := hDS A K' F' c' ξ ρ φ c y hres hφI hS.inv hy hcut
      exact ⟨mulInvMinorsIdeal A.space ρ y, hd.1, fun h => absurd h hc, fun _ => ⟨y, hy, rfl, hd.2⟩⟩
  have hgood : ∀ R ∈ B.space, (1 : B.K) ∉ restrictIdeal A.space ρ σ R → Desingularization.LogRegularModels.IsLogRegular B.F.π R ∧ IsPrincipalAt J' R := by
    intro R hR h1
    have h := (hSG'.1 R hR).2 h1
    exact ⟨h.1, hJ'P h.2 R hR⟩
  obtain ⟨a, ha, hanbl, hamono⟩ := hES B J' (restrictIdeal A.space ρ σ) hBE hJ'st hσP hgood
  have hXB : Desingularization.LogRegularModels.IsNormalVariety F'.X := F'.var
  have haI : Desingularization.LogRegularModels.IsCoherentIdeal F'.X a := ha.1.1
  have ha1 : B.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) := ((hStrictlyStable B).2.1 a ha).1
  have hnbl : Desingularization.LogRegularModels.normalizedBlowup F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) = Desingularization.LogRegularModels.normalizedBlowup F'.X a :=
    hN2.icl hXB (hIc.idl haI) haI fun R _ => (hIc.span (R := R) (I := a R)).2.2.2
  have hgl := hGS A ξ r c E φ σ K' F' c' ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) hS hres ha1.1 (by
      rw [hnbl]; exact fun T hT => (hanbl T hT).1) (by
      by_cases hc : c = 0
      · exact Or.inl hc
      · obtain ⟨y, hy, rfl, hgen⟩ := hJ'd hc
        refine Or.inr ⟨y, hy, ?_, hJ'st.1.1, hgen⟩
        rw [hnbl]; exact fun T hT => (hanbl T hT).2)
  obtain ⟨s₁, d, e, hsnc⟩ := hgl
  have hSO' := hSO K' A.j F' c'
  have hπ'st : B.IsStable F'.π := hSO'.1
  have hPst : B.IsStable (mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d)) :=
    (hSO'.2 _ _ ((hSO'.2 _ _ hπ'st hπ'st).2.2 s₁) ((hSO'.2 _ _ ha1 ha1).2.2 d)).2.1
  obtain ⟨hJ0st, hJ0sst, hJ0cl⟩ := hRS'.2 _ hPst
  set P := mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d) with hPdef
  set J0 := preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal P) with hJ0def
  have hJ0I : Desingularization.LogRegularModels.IsCoherentIdeal A.space J0 := hJ0st.1.1
  have hclI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (closureIdeal ξ) := (hI.closure hX hS.mem hS.ne).1
  have hECoherent : ∀ i, Desingularization.LogRegularModels.IsCoherentIdeal A.space (E i) := fun i => (hS.E_st i).1.1.1
  have hX2I : Desingularization.LogRegularModels.IsCoherentIdeal A.space (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
    (hI.ops (hI.ops ((hI.ops hJ0I hJ0I).2.2.1 e) hclI).1 ((hI.ops hJ0I hJ0I).2.2.1 (e + 2 * e))).2.1
  have hX1I := isCoherentIdeal_add_sum hV hI hX E hECoherent hX2I
  have hJI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := (hI.ops hJ0I hX1I).1
  have hSBA := hStrictlyStable A
  have hJ0ss : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J0 := hJ0sst
  have hsst : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := by
    have hops := hSBA.2.2.2.2.1
    have hEs : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (sumIdeal E) := hSBA.2.2.2.2.2.1 r E fun i => hSBA.2.2.1 _ (hS.E_st i)
    have h2 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
      (hops _ _ (hops _ _ ((hops _ _ hJ0ss hJ0ss).2.2 e) hS.inv).1 ((hops _ _ hJ0ss hJ0ss).2.2 (e + 2 * e))).2.1
    exact (hops _ _ hJ0ss (hops _ _ hEs h2).2.1).1
  have hπφ : ∀ R ∈ A.space, A.F.π R ⊆ Desingularization.LogRegularModels.radical R (J0 R) := by
    intro R hR f hf
    have hpull : Desingularization.LogRegularModels.pullback A.space A.F.π R = A.F.π R := hI.pull_self hX A.F.idl hR
    have h1 : f ∈ Desingularization.LogRegularModels.radical R (φ R) := hS.phi.1.1.2.2 R hR (by rw [hpull]; exact hf)
    obtain ⟨hfR, n, hn⟩ := h1
    rw [spanIn_eq_self_of_isCoherentIdeal hV hI hX hφI hR] at hn
    obtain ⟨-, n', hn'⟩ := (hJ0cl R hR).2 hn
    refine ⟨hfR, n * n', ?_⟩
    rw [pow_mul]; exact hn'
  have hcos := isCosupportedIn_weightedBlowupIdeal hV hI hX (E := sumIdeal E) e (2 * e) hJ0I hπφ hclI hX1I
  have hJst : A.IsStable (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := hSBA.1 _ hJI hcos hsst
  have hone : ∀ R ∈ A.space, (1 : A.K) ∈ J0 R → (1 : A.K) ∈ weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e) R :=
    fun R _ h => one_mem_weightedBlowupIdeal e (2 * e) h
  have hφ1 : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → (1 : A.K) ∈ J0 R := fun R hR h =>
    one_mem_of_one_mem_radical (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJ0I hR) ((hJ0cl R hR).2 h)
  have hmono1 : ∀ R ∈ A.space, (1 : A.K) ∈ J0 R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) R :=
    fun R hR h => isMonomialIdeal_of_one_mem (subset_of_isCoherentIdeal hV hI hX A.F.idl hR) (subset_of_isCoherentIdeal hV hI hX hJI hR)
      (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJI hR) (hone R hR h)
  refine ⟨weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e), hJst, fun R hR h => hone R hR (hφ1 R hR h), hsnc, ?_⟩
  intro R hR hle
  by_cases hσ1 : (1 : A.K) ∈ σ R
  · exact hmono1 R hR (hφ1 R hR (hle hσ1))
  by_cases hRξ : R ≤ ξ
  swap
  · exact hmono1 R hR ((hJ0cl R hR).1 ⟨R.one_mem, fun h => absurd h hRξ⟩)
  obtain ⟨hR'X, hclM, hsumM, hσπ, hpre⟩ := hSG'.2 R hR hRξ hσ1
  have hσ' := hσπ hle
  have hgoodR' : Desingularization.LogRegularModels.IsLogRegular F'.π (residueImage ρ R) := by
    by_cases h : (1 : K') ∈ restrictIdeal A.space ρ σ (residueImage ρ R)
    · exact F'.reg _ hR'X (hσ' h)
    · exact ((hSG'.1 _ hR'X).2 h).1
  have hMB := hMonomialIdealProperties B
  have haM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) (residueImage ρ R) := hamono _ hR'X hσ'
  have hπM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π F'.π (residueImage ρ R) := hMB.2.2.2.2.1 F'.π hπ'st.1 _ hR'X (pp _ hR'X)
  have hops' := hMB.2.2.2.1 _ hR'X
  have hPM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π P (residueImage ρ R) :=
    (hops' _ _ ((hops' _ _ hπM hπM).2.2 s₁) ((hops' _ _ haM haM).2.2 d)).1
  have hiPM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal P) (residueImage ρ R) := (hMB.2.2.1 P hPst.1 _ hR'X hgoodR' hPM).1
  have hJ0M : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J0 R := hpre _ (hIc.idl hPst.1.1) hiPM
  have hopsA := (hMonomialIdealProperties A).2.2.2.1 R hR
  have h2 : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) R :=
    (hopsA _ _ (hopsA _ _ ((hopsA _ _ hJ0M hJ0M).2.2 e) hclM).1 ((hopsA _ _ hJ0M hJ0M).2.2 (e + 2 * e))).2.1
  exact (hopsA _ _ hJ0M (hopsA _ _ hsumM h2).2.1).1

end Desingularization.SemistableReduction.SingularLocusIdeals
