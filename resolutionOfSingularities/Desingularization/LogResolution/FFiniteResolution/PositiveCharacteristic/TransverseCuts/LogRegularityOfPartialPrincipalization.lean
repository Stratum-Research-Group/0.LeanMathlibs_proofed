import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.PartialPrincipalizationLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_stableIdeal_isLogRegular_of_partialPrincipalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hG : GradedSubalgebraProperties k)
    (hSO : StableUnderIdealOps k) (hStrictlyStableIdealProperties : StrictlyStableIdealProperties k) (hMonomialIdealProperties : MonomialIdealProperties k) (hCS : ExtendFromInvariantOpenIsStable k) (hLF : LocalizationProperties k) (hLK : LocalizationPreservesProperties k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (hset : IsPrincipalBoundaryComponentIdeals A φ E) (hl : DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ)
    {I₂ : IdealSheaf k A.K} {F₂ : TorusVarietyWithBoundary k A.K A.j} {c₂ : PresentationChain F₂ F₂.X} {pp₂ : BoundaryIdealPrincipal F₂} (hS : PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂)
    {FP : TorusVarietyWithBoundary k A.K A.j} {cP : PresentationChain FP FP.X} {ppP : BoundaryIdealPrincipal FP} {J : IdealSheaf k A.K}
    (hXP : FP.X = {R ∈ F₂.X | pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R}) (hlocP : BallAppending.IsLocalization F₂ FP c₂ cP unitIdeal)
    (hJ : (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP).IsStable J) (hJ1 : ∀ R ∈ FP.X, (1 : A.K) ∈ pullback A.space φ R → (1 : A.K) ∈ J R)
    (hJsnc : ∀ R ∈ normalizedBlowup FP.X J, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R)
    (hJmono : ∀ R ∈ FP.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsMonomialIdeal F₂.π J R) :
    ∃ Jb : IdealSheaf k A.K, (withFrame A F₂ c₂ pp₂).IsStable Jb ∧ (∀ R ∈ F₂.X, (1 : A.K) ∈ pullback A.space φ R → (1 : A.K) ∈ Jb R) ∧
      ∀ R₃ ∈ normalizedBlowup F₂.X Jb, ∀ ξ'', (ξ'' = ξ ∨ ξ'' ∈ l) → R₃ ≤ ξ'' → IsLogRegular A.boundaryIdeal R₃ := by
  have hX := A.F.var
  have hW := F₂.var
  have hσ : A.IsStable (prodClosureIdeals l) := isStable_prodClosureIdeals hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hkp := hLK A I₂ F₂ c₂ pp₂ hS.loc
  have hσ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space (prodClosureIdeals l)) := hkp.2.1 _ hσ
  have hφ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space φ) := hkp.2.1 _ hφ
  have hσ₂I : IsCoherentIdeal F₂.X (pullback A.space (prodClosureIdeals l)) := hσ₂.1.1
  have hφ₂I : IsCoherentIdeal F₂.X (pullback A.space φ) := hφ₂.1.1
  have hpre := hkp.2.2.2.2.2.2 N E φ hset.1 hS.iso
  have hunit₂ : ∀ R ∈ F₂.X, (1 : A.K) ∈ pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R := hpre.2.1
  have pi₂ : ∀ R ∈ F₂.X, F₂.π R = A.boundaryIdeal R := hkp.2.2.2.1
  have hRP : ∀ R ∈ FP.X, R ∈ F₂.X ∧ pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R := fun R h => by rw [hXP] at h; exact h
  have hξ₂ := hS.xi
  have hξP : ξ ∈ FP.X := by rw [hXP]; exact hξ₂
  obtain ⟨hJb, -, hnbl⟩ := hCS (withFrame A F₂ c₂ pp₂) FP cP hlocP J hJ
  have hJbI : IsCoherentIdeal F₂.X (extendFromOpen FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J)) := hJb.1.1
  have snc2 : ∀ R ∈ F₂.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsSimpleNormalCrossingsAt A.boundaryIdeal R := by
    intro R hR hsub
    by_cases h1 : (1 : A.K) ∈ pullback A.space (prodClosureIdeals l) R
    · obtain ⟨hRX, hRφ⟩ := (hunit₂ R hR).1 (hsub h1)
      exact isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hRX) (isSimpleNormalCrossingsAt_of_one_mem hset.1 hRX hRφ)
    · exact hS.sncOfPullbackProper R hR h1
  have good2 : ∀ R ∈ F₂.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsLogRegular F₂.π R :=
    fun R hR hsub => isLogRegular_congr (pi₂ R hR) (isLogRegular_of_isSimpleNormalCrossingsAt (snc2 R hR hsub))
  have hleo := hI.le_open (isOpenIn_self hV hW) hσ₂I hφ₂I
  have hFPopen : IsOpenIn FP.X F₂.X := by
    have h := hlocP.op; rw [normalizedBlowup_unitIdeal hB hV hI hN hW F₂.idl] at h; exact h
  have hV₀open : IsOpenIn (FP.X ∩ {R ∈ F₂.X | pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R}) F₂.X := hV.inter hFPopen hleo.1
  have hAminv := hleo.2 F₂.G F₂.inv hσ₂.1.2.1 hφ₂.1.2.1
  have hFPinv : F₂.G.IsCoveredByGradedCharts FP.X := by have h := FP.inv; rw [hlocP.G_eq] at h; exact h
  have hV₀inv := hG.interInv A.K A.j F₂.G _ _ hFPinv hAminv
  have eπ : ∀ R ∈ FP.X, pullback FP.X FP.π R = pullback F₂.X F₂.π R := fun R hR => by
    rw [hI.pull_self FP.var FP.idl hR, hlocP.π_eq R hR]
  have qV₀ : ∀ I : IdealSheaf k A.K, cP.IsStableIdeal FP.X I →
      F₂.IsAdmissibleIdeal (FP.X ∩ {R ∈ F₂.X | pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R}) I := by
    intro I hQ
    refine ⟨isCoherentIdeal_of_subset hQ.1.1 Set.inter_subset_left, ?_, fun R hR => ?_⟩
    · have h := hQ.1.2.1; rw [hlocP.G_eq] at h; exact isHomogeneousIdeal_of_subset h Set.inter_subset_left
    · rw [← eπ R hR.1]; exact hQ.1.2.2 R hR.1
  have hiclSt : cP.IsStableIdeal FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) := ((hStrictlyStableIdealProperties (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP)).2.1 J hJ).1
  have hξAm : pullback A.space (prodClosureIdeals l) ξ ⊆ pullback A.space φ ξ :=
    (subset_of_isCoherentIdeal hI hV hW hσ₂I hξ₂.1).trans (subset_of_one_mem_of_spanIn_eq (spanIn_pullback _ _ _) ((hunit₂ ξ hξ₂.1).2 ⟨hξ, hξφ⟩))
  have hmonoIcl := (hMonomialIdealProperties (withFrame A F₂ c₂ pp₂)).1 _ J hV₀open hV₀inv (fun R h => good2 R h.2.1 h.2.2) (qV₀ J hJ)
    (fun R h => hJmono R h.1 h.2.2)
  have hmonoCl := (hMonomialIdealProperties (withFrame A F₂ c₂ pp₂)).2.1 _ _ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) hleo.1 hAminv (fun R h => good2 R h.1 h.2)
    ⟨Set.inter_subset_right, hV₀open.2⟩ hV₀inv ⟨ξ, hξP, hξ₂.1, hξAm⟩ (qV₀ _ hiclSt) hmonoIcl
  have mono : ∀ R ∈ F₂.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsMonomialIdeal F₂.π (extendFromOpen FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J)) R := by
    intro R hR hsub
    refine isMonomialIdeal_congr rfl ?_ (hmonoCl R ⟨hR, hsub⟩)
    ext f
    constructor
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun R' hR' hle => hf R' hR'.1 hle⟩
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun R' hR' hle => hf R' ⟨hR', mem_of_le_of_isOpenIn hB hV hW hleo.1 ⟨hR, hsub⟩ (hRP R' hR').1 hle⟩ hle⟩
  refine ⟨extendFromOpen FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J), hJb, ?_, ?_⟩
  · intro R hR h1
    refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
    have h1' : (1 : A.K) ∈ pullback A.space φ R' := by
      rw [hI.gen hW hφ₂I hR (hRP R' hR').1 hle]; exact subset_spanIn _ h1
    exact hIc.span.2.2.1 (subset_spanIn _ (hJ1 R' hR' h1'))
  · intro R₃ hR₃ ξ'' hξ'' hle
    have hv := hN.var hW hJbI
    obtain ⟨R₂, hR₂, hd⟩ := hv.2.1.1 R₃ hR₃
    have hR₃l : BirationalSubalgebras.IsLocalSubalgebra R₃ := isLocalSubalgebra_of_mem hB hV hv.1 hR₃
    have e3 : pullback F₂.X F₂.π R₃ = A.boundaryIdeal R₃ := ((hLF A I₂ F₂ c₂ hS.loc).2.2.2.1 R₃ hR₃l ⟨R₂, hR₂, hd⟩).1
    rcases hS.split R₂ hR₂ with hAp | hAm
    · rcases hξ'' with rfl | hξl
      · have hR₃P : R₃ ∈ normalizedBlowup FP.X J := by
          rw [hnbl]; exact ⟨hR₃, R₂, by rw [hXP]; exact ⟨hR₂, hAp⟩, hd⟩
        exact isLogRegular_of_isSimpleNormalCrossingsAt (hJsnc R₃ hR₃P hle)
      · exact absurd hAp (hS.pullbackNotSubsetProdClosure R₂ hR₂ ξ'' hξl (hd.1.trans hle))
    · have hg := ((hMonomialIdealProperties (withFrame A F₂ c₂ pp₂)).2.2.1 _ hJb.1 R₂ hR₂ (good2 R₂ hR₂ hAm) (mono R₂ hR₂ hAm)).2 R₃ hR₃ hd
      exact isLogRegular_congr e3.symm hg

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
