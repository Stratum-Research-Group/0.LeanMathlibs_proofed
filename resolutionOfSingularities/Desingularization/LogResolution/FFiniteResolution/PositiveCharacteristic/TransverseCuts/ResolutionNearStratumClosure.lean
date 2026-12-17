import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MulSumPowIdealCoherence
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
universe u

theorem resolutionNearStratumClosure_of_sncOnFiniteChartCover {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hSO : StableUnderIdealOps k) (hRE : ExistsRestrictionToClosure k) (hRestrictResolvable : RestrictionIsResolvableOfCoherent k) (hRS : StableIdealsRestrict k)
    (hES : SncModelOfResolvable k) (hSG : RestrictionLogRegularNearNbhd k) (hGS : SncOnFiniteChartCover k) (hStrictlyStableIdealProperties : StrictlyStableIdealProperties k) (hCB : TransverseCutProperties k)
    (hMonomialIdealProperties : MonomialIdealProperties k) : ResolutionNearStratumClosure k := by
  intro A ξ r c m s E φ σ hS hc0 hs hcod hsm
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨affineChart, hA0, hξA0, -⟩ := hV.pt hX hS.mem
  have hξloc : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξA0).1
  obtain ⟨K', _, _, ρ, hρ⟩ := exists_isResidueMap hB ξ hξloc
  have hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c :=
    fun R hR hRξ h1 => isCutOutByBoundary_of_transverseCutWithBoundaryIdeals (hS.cut R hR hRξ h1)
  have hφI : IsCoherentIdeal A.space φ := hS.phi.1.1.1
  have hσI : IsCoherentIdeal A.space σ := hS.sig.1.1.1
  obtain ⟨F', c', pp, hres⟩ := hRE A ξ K' ρ φ r c hS.mem hρ hS.inv hS.phi hS.unit hcut hS.usnc
  let B : LocalizedFrame k := ⟨K', A.j, F', c', pp⟩
  have hBE : B.HasRelativeResolution := hRestrictResolvable A K' F' c' pp ξ ρ φ r c m s hres hφI hS.unit hcut hs hcod hsm
  have hRS' := hRS A K' F' c' ξ ρ φ hres hS.phi.1 hS.inv
  have hσst : B.IsStable (restrictIdeal A.space ρ σ) := hRS'.1 σ hS.sig.1 fun R hR f hf =>
    mem_radicalIn_of_mem (subset_of_isCoherentIdeal hV hI hX hσI hR (hS.le R hR hf)) (hS.le R hR hf)
  have hSG' := hSG A ξ r c E φ σ K' F' c' ρ hS hres
  have hσP : IsStablePrincipal B (restrictIdeal A.space ρ σ) := ⟨hσst, fun R hR => (hSG'.1 R hR).1⟩
  obtain ⟨J', hJ'st, hJ'P, hJ'd⟩ : ∃ J', B.IsStable J' ∧ (c = 0 → ∀ R ∈ B.space, IsPrincipalAt J' R) ∧
      (c ≠ 0 → ∃ y : Fin c → A.K, IsMinimalGenerators ξ y ∧ J' = minorsIdeal A.space ρ y ∧ ∀ O, GlobalPresentations.IsAffineChart O → spec O ⊆ A.space →
        O ≤ ξ → IsGeneratedOn (GlobalPresentations.normalization (residueImage ρ O)) (minorsIdeal A.space ρ y)
          (mulInverseIdeal (GlobalPresentations.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) := by
    by_cases hc : c = 0
    · exact ⟨unitIdeal, isStable_unitIdeal hV hI hStrictlyStableIdealProperties B, fun _ R _ => isPrincipalAt_unitIdeal R, fun h => absurd hc h⟩
    · exact absurd hc0 hc
  have hgood : ∀ R ∈ B.space, (1 : B.K) ∉ restrictIdeal A.space ρ σ R → IsLogRegular B.F.π R ∧ IsPrincipalAt J' R := by
    intro R hR h1
    have h := (hSG'.1 R hR).2 h1
    exact ⟨h.1, hJ'P h.2 R hR⟩
  obtain ⟨a, ha, hanbl, hamono⟩ := hES B J' (restrictIdeal A.space ρ σ) hBE hJ'st hσP hgood
  have hXB : IsNormalSeparatedVariety F'.X := F'.var
  have haI : IsCoherentIdeal F'.X a := ha.1.1
  have ha1 : B.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) := ((hStrictlyStableIdealProperties B).2.1 a ha).1
  have hnbl : normalizedBlowup F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) = normalizedBlowup F'.X a :=
    hN2.icl hXB (hIc.idl haI) haI fun R _ => (hIc.span (R := R) (I := a R)).2.2.2
  have hgl := hGS A ξ r c E φ σ K' F' c' ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) hS hres ha1.1 (by
      rw [hnbl]; exact fun T hT => (hanbl T hT).1) (by
      by_cases hc : c = 0
      · exact Or.inl hc
      · obtain ⟨y, hy, rfl, hgen⟩ := hJ'd hc
        refine Or.inr ⟨y, hy, ?_, hJ'st.1.1, hgen⟩
        rw [hnbl]; exact fun T hT => (hanbl T hT).2)
  obtain ⟨s₁, d, e, hsnc⟩ := hgl
  have hSO' := hSO K' A.j F' c'
  have hπ'st : B.IsStable F'.π := hSO'.1
  have hPst : B.IsStable (mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) d)) :=
    (hSO'.2 _ _ ((hSO'.2 _ _ hπ'st hπ'st).2.2 s₁) ((hSO'.2 _ _ ha1 ha1).2.2 d)).2.1
  obtain ⟨hJ0st, hJ0sst, hJ0cl⟩ := hRS'.2 _ hPst
  set P := mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) d) with hPdef
  set J0 := preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal P) with hJ0def
  have hJ0I : IsCoherentIdeal A.space J0 := hJ0st.1.1
  have hclI : IsCoherentIdeal A.space (closureIdeal ξ) := (hI.closure hX hS.mem hS.ne).1
  have hEI : ∀ i, IsCoherentIdeal A.space (E i) := fun i => (hS.E_st i).1.1.1
  have hX2I : IsCoherentIdeal A.space (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
    (hI.ops (hI.ops ((hI.ops hJ0I hJ0I).2.2.1 e) hclI).1 ((hI.ops hJ0I hJ0I).2.2.1 (e + 2 * e))).2.1
  have hX1I := isCoherentIdeal_addIdeal_sumIdeal hV hI hX E hEI hX2I
  have hJI : IsCoherentIdeal A.space (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := (hI.ops hJ0I hX1I).1
  have hSBA := hStrictlyStableIdealProperties A
  have hJ0ss : IsStrictlyStable A.c J0 := hJ0sst
  have hsst : IsStrictlyStable A.c (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := by
    have hops := hSBA.2.2.2.2.1
    have hEs : IsStrictlyStable A.c (sumIdeal E) := hSBA.2.2.2.2.2.1 r E fun i => hSBA.2.2.1 _ (hS.E_st i)
    have h2 : IsStrictlyStable A.c (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
      (hops _ _ (hops _ _ ((hops _ _ hJ0ss hJ0ss).2.2 e) hS.inv).1 ((hops _ _ hJ0ss hJ0ss).2.2 (e + 2 * e))).2.1
    exact (hops _ _ hJ0ss (hops _ _ hEs h2).2.1).1
  have hπφ : ∀ R ∈ A.space, A.F.π R ⊆ radicalIn R (J0 R) := by
    intro R hR f hf
    have hpull : pullback A.space A.F.π R = A.F.π R := hI.pull_self hX A.F.idl hR
    have h1 : f ∈ radicalIn R (φ R) := hS.phi.1.1.2.2 R hR (by rw [hpull]; exact hf)
    obtain ⟨hfR, n, hn⟩ := h1
    rw [spanIn_eq_self_of_isCoherentIdeal hV hI hX hφI hR] at hn
    obtain ⟨-, n', hn'⟩ := (hJ0cl R hR).2 hn
    refine ⟨hfR, n * n', ?_⟩
    rw [pow_mul]; exact hn'
  have hcos := isCosupportedIn_mulSumPowIdeal hV hI hX (E := sumIdeal E) e (2 * e) hJ0I hπφ hclI hX1I
  have hJst : A.IsStable (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := hSBA.1 _ hJI hcos hsst
  have hone : ∀ R ∈ A.space, (1 : A.K) ∈ J0 R → (1 : A.K) ∈ mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e) R :=
    fun R _ h => one_mem_mulSumPowIdeal e (2 * e) h
  have hφ1 : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → (1 : A.K) ∈ J0 R := fun R hR h =>
    one_mem_of_one_mem_radicalIn (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJ0I hR) ((hJ0cl R hR).2 h)
  have hmono1 : ∀ R ∈ A.space, (1 : A.K) ∈ J0 R → IsMonomialIdeal A.F.π (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) R :=
    fun R hR h => isMonomialIdeal_of_one_mem (subset_of_isCoherentIdeal hV hI hX A.F.idl hR) (subset_of_isCoherentIdeal hV hI hX hJI hR)
      (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJI hR) (hone R hR h)
  refine ⟨mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e), hJst, fun R hR h => hone R hR (hφ1 R hR h), hsnc, ?_⟩
  intro R hR hle
  by_cases hσ1 : (1 : A.K) ∈ σ R
  · exact hmono1 R hR (hφ1 R hR (hle hσ1))
  by_cases hRξ : R ≤ ξ
  swap
  · exact hmono1 R hR ((hJ0cl R hR).1 ⟨R.one_mem, fun h => absurd h hRξ⟩)
  obtain ⟨hR'X, hclM, hsumM, hσπ, hpre⟩ := hSG'.2 R hR hRξ hσ1
  have hσ' := hσπ hle
  have hgoodR' : IsLogRegular F'.π (residueImage ρ R) := by
    by_cases h : (1 : K') ∈ restrictIdeal A.space ρ σ (residueImage ρ R)
    · exact F'.reg _ hR'X (hσ' h)
    · exact ((hSG'.1 _ hR'X).2 h).1
  have hMB := hMonomialIdealProperties B
  have haM : IsMonomialIdeal F'.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) (residueImage ρ R) := hamono _ hR'X hσ'
  have hπM : IsMonomialIdeal F'.π F'.π (residueImage ρ R) := hMB.2.2.2.2.1 F'.π hπ'st.1 _ hR'X (pp _ hR'X)
  have hops' := hMB.2.2.2.1 _ hR'X
  have hPM : IsMonomialIdeal F'.π P (residueImage ρ R) :=
    (hops' _ _ ((hops' _ _ hπM hπM).2.2 s₁) ((hops' _ _ haM haM).2.2 d)).1
  have hiPM : IsMonomialIdeal F'.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal P) (residueImage ρ R) := (hMB.2.2.1 P hPst.1 _ hR'X hgoodR' hPM).1
  have hJ0M : IsMonomialIdeal A.F.π J0 R := hpre _ (hIc.idl hPst.1.1) hiPM
  have hopsA := (hMonomialIdealProperties A).2.2.2.1 R hR
  have h2 : IsMonomialIdeal A.F.π (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) R :=
    (hopsA _ _ (hopsA _ _ ((hopsA _ _ hJ0M hJ0M).2.2 e) hclM).1 ((hopsA _ _ hJ0M hJ0M).2.2 (e + 2 * e))).2.1
  exact (hopsA _ _ hJ0M (hopsA _ _ hsumM h2).2.1).1

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
