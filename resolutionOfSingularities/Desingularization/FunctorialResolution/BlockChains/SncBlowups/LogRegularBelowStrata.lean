import Desingularization.SemistableReduction.SncBlowups.LogRegularBelowStrata
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableIdealBelowStratum
open scoped BigOperators

namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals

universe u

section

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_isStable_ideal_isLogRegular_below_strata (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hIc : IntegralClosureProperties k) (hG : GradingProperties k)
    (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hStrictlyStable : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hMonomialIdealProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (hCS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.InvariantOpenClosureStable k) (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hLK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (hset : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsPrincipalSncOffLocus A φ E) (hl : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ)
    {I₂ : Desingularization.LogRegularModels.IdealSheaf k A.K} {F₂ : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {c₂ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F₂ F₂.X} {pp₂ : IsPrincipalUniformizer F₂} (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂)
    {FP : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {cP : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain FP FP.X} {ppP : IsPrincipalUniformizer FP} {J : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hXP : FP.X = {R ∈ F₂.X | pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R}) (hlocP : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization F₂ FP c₂ cP oneIdeal)
    (hJ : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) FP cP ppP).IsStable J) (hJ1 : ∀ R ∈ FP.X, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R → (1 : A.K) ∈ J R)
    (hJsnc : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup FP.X J, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R)
    (hJmono : ∀ R ∈ FP.X, Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R → Desingularization.LogRegularModels.IsMonomialIdeal F₂.π J R) :
    ∃ Jb : Desingularization.LogRegularModels.IdealSheaf k A.K, (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂).IsStable Jb ∧ (∀ R ∈ F₂.X, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R → (1 : A.K) ∈ Jb R) ∧
      ∀ R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup F₂.X Jb, ∀ ξ'', (ξ'' = ξ ∨ ξ'' ∈ l) → R₃ ≤ ξ'' → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R₃ := by
  have hX := A.F.var
  have hW := F₂.var
  have hσ : A.IsStable (listProdClosureIdeal l) := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_listProdClosureIdeal hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hkp := hLK A I₂ F₂ c₂ pp₂ hS.loc
  have hσ₂ : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂).IsStable (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) := hkp.2.1 _ hσ
  have hφ₂ : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂).IsStable (Desingularization.LogRegularModels.pullback A.space φ) := hkp.2.1 _ hφ
  have hσ₂I : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) := hσ₂.1.1
  have hφ₂I : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.pullback A.space φ) := hφ₂.1.1
  have hpre := hkp.2.2.2.2.2.2 N E φ hset.1 hS.iso
  have hunit₂ : ∀ R ∈ F₂.X, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R := hpre.2.1
  have pi₂ : ∀ R ∈ F₂.X, F₂.π R = A.uniformizerIdeal R := hkp.2.2.2.1
  have hRP : ∀ R ∈ FP.X, R ∈ F₂.X ∧ Desingularization.LogRegularModels.pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R := fun R h => by rw [hXP] at h; exact h
  have hξ₂ := hS.xi
  have hξP : ξ ∈ FP.X := by rw [hXP]; exact hξ₂
  obtain ⟨hJb, -, hnbl⟩ := hCS (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) FP cP hlocP J hJ
  have hJbI : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.extendByClosure FP.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J)) := hJb.1.1
  have snc2 : ∀ R ∈ F₂.X, Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R := by
    intro R hR hsub
    by_cases h1 : (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R
    · obtain ⟨hRX, hRφ⟩ := (hunit₂ R hR).1 (hsub h1)
      exact isRegularWithNormalCrossings_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.uniformizerIdeal_eq_boundaryIdeal hI A hRX) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_of_isSncOffLocus hset.1 hRX hRφ)
    · exact hS.regularNCOfPullbackProper R hR h1
  have good2 : ∀ R ∈ F₂.X, Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R → Desingularization.LogRegularModels.IsLogRegular F₂.π R :=
    fun R hR hsub => isLogRegular_congr (pi₂ R hR) (isLogRegular_of_isRegularWithNormalCrossings (snc2 R hR hsub))
  have hleo := hI.le_open (isOpenSubspace_self hV hW) hσ₂I hφ₂I
  have hFPopen : Desingularization.LogRegularModels.IsOpenSubspace FP.X F₂.X := by
    have h := hlocP.op; rw [normalizedBlowup_oneIdeal hB hV hI hN hW F₂.idl] at h; exact h
  have hV₀open : Desingularization.LogRegularModels.IsOpenSubspace (FP.X ∩ {R ∈ F₂.X | pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R}) F₂.X := hV.inter hFPopen hleo.1
  have hAminv := hleo.2 F₂.G F₂.inv hσ₂.1.2.1 hφ₂.1.2.1
  have hFPinv : F₂.G.IsCoveredByInvariantCharts FP.X := by have h := FP.inv; rw [hlocP.G_eq] at h; exact h
  have hV₀inv := hG.interInv A.K A.j F₂.G _ _ hFPinv hAminv
  have eπ : ∀ R ∈ FP.X, Desingularization.LogRegularModels.pullback FP.X FP.π R = Desingularization.LogRegularModels.pullback F₂.X F₂.π R := fun R hR => by
    rw [hI.pull_self FP.var FP.idl hR, hlocP.π_eq R hR]
  have qV₀ : ∀ I : Desingularization.LogRegularModels.IdealSheaf k A.K, cP.IsStable FP.X I →
      F₂.IsAdmissibleIdeal (FP.X ∩ {R ∈ F₂.X | pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R}) I := by
    intro I hQ
    refine ⟨isCoherentIdeal_of_subset hQ.1.1 Set.inter_subset_left, ?_, fun R hR => ?_⟩
    · have h := hQ.1.2.1; rw [hlocP.G_eq] at h; exact isInvariantIdeal_of_subset h Set.inter_subset_left
    · rw [← eπ R hR.1]; exact hQ.1.2.2 R hR.1
  have hiclSt : cP.IsStable FP.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) := ((hStrictlyStable (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) FP cP ppP)).2.1 J hJ).1
  have hξAm : Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) ξ ⊆ Desingularization.LogRegularModels.pullback A.space φ ξ :=
    (subset_of_isCoherentIdeal hI hV hW hσ₂I hξ₂.1).trans (coe_subset_of_one_mem (spanIn_pullback _ _ _) ((hunit₂ ξ hξ₂.1).2 ⟨hξ, hξφ⟩))
  have hmonoIcl := (hMonomialIdealProperties (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂)).1 _ J hV₀open hV₀inv (fun R h => good2 R h.2.1 h.2.2) (qV₀ J hJ)
    (fun R h => hJmono R h.1 h.2.2)
  have hmonoCl := (hMonomialIdealProperties (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂)).2.1 _ _ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) hleo.1 hAminv (fun R h => good2 R h.1 h.2)
    ⟨Set.inter_subset_right, hV₀open.2⟩ hV₀inv ⟨ξ, hξP, hξ₂.1, hξAm⟩ (qV₀ _ hiclSt) hmonoIcl
  have mono : ∀ R ∈ F₂.X, Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R → Desingularization.LogRegularModels.IsMonomialIdeal F₂.π (Desingularization.LogRegularModels.extendByClosure FP.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J)) R := by
    intro R hR hsub
    refine isMonomialIdeal_congr rfl ?_ (hmonoCl R ⟨hR, hsub⟩)
    ext f
    constructor
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun R' hR' hle => hf R' hR'.1 hle⟩
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun R' hR' hle => hf R' ⟨hR', mem_of_isOpenSubspace_of_le hB hV hW hleo.1 ⟨hR, hsub⟩ (hRP R' hR').1 hle⟩ hle⟩
  refine ⟨Desingularization.LogRegularModels.extendByClosure FP.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J), hJb, ?_, ?_⟩
  · intro R hR h1
    refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
    have h1' : (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R' := by
      rw [hI.gen hW hφ₂I hR (hRP R' hR').1 hle]; exact subset_spanIn _ h1
    exact hIc.span.2.2.1 (subset_spanIn _ (hJ1 R' hR' h1'))
  · intro R₃ hR₃ ξ'' hξ'' hle
    have hv := hN.var hW hJbI
    obtain ⟨R₂, hR₂, hd⟩ := hv.2.1.1 R₃ hR₃
    have hR₃l : BirationalAlgebra.IsLocalSubalgebra R₃ := isLocalSubalgebra_of_mem hB hV hv.1 hR₃
    have e3 : Desingularization.LogRegularModels.pullback F₂.X F₂.π R₃ = A.uniformizerIdeal R₃ := ((hLF A I₂ F₂ c₂ hS.loc).2.2.2.1 R₃ hR₃l ⟨R₂, hR₂, hd⟩).1
    rcases hS.split R₂ hR₂ with hAp | hAm
    · rcases hξ'' with rfl | hξl
      · have hR₃P : R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup FP.X J := by
          rw [hnbl]; exact ⟨hR₃, R₂, by rw [hXP]; exact ⟨hR₂, hAp⟩, hd⟩
        exact isLogRegular_of_isRegularWithNormalCrossings (hJsnc R₃ hR₃P hle)
      · exact absurd hAp (hS.pullbackNotSubsetProdClosure R₂ hR₂ ξ'' hξl (hd.1.trans hle))
    · have hg := ((hMonomialIdealProperties (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂)).2.2.1 _ hJb.1 R₂ hR₂ (good2 R₂ hR₂ hAm) (mono R₂ hR₂ hAm)).2 R₃ hR₃ hd
      exact isLogRegular_congr e3.symm hg

end

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
