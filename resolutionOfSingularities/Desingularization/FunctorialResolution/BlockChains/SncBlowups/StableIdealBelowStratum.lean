import Desingularization.SemistableReduction.SncBlowups.StableIdealBelowStratum
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.PartialPrincipalization
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_isStable_ideal_snc_below_stratum (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hLE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k)
    (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hUS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.UnitRadiusSncOfLocalization k) (hLK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hLS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (r m s : ℕ) (hset : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsPrincipalSncOffLocus A φ E) (hl : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ)
    (hcod : A.CodimLE m) (hsm : A.ExistsIdealSeeingOfSmaller m s) (hsr : s < r) (hne : ξ ≠ ⊤) (hsst : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ)) (α : Fin r → Fin N)
    (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → (∀ ξ' r', r < r' → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ' r' → ¬ R ≤ ξ') →
      CutWithBoundaryIdeals A.F.π ξ R (fun i => E (α i)) 0)
    (hdeep : ∀ ξ' r', r < r' → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ' r' → ξ' ∈ l)
    {I₂ : Desingularization.LogRegularModels.IdealSheaf k A.K} {F₂ : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {c₂ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F₂ F₂.X} {pp₂ : IsPrincipalUniformizer F₂} (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂) :
    ∃ (FP : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (cP : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain FP FP.X) (ppP : IsPrincipalUniformizer FP) (J : Desingularization.LogRegularModels.IdealSheaf k A.K),
      FP.X = {R ∈ F₂.X | pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R} ∧ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization F₂ FP c₂ cP oneIdeal ∧
      (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) FP cP ppP).IsStable J ∧ (∀ R ∈ FP.X, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R → (1 : A.K) ∈ J R) ∧
      (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup FP.X J, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R) ∧
      ∀ R ∈ FP.X, Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R → Desingularization.LogRegularModels.IsMonomialIdeal F₂.π J R := by
  have hX := A.F.var
  have hW := F₂.var
  have hσ : A.IsStable (listProdClosureIdeal l) := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_listProdClosureIdeal hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hkp := hLK A I₂ F₂ c₂ pp₂ hS.loc
  have hσ₂ : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂).IsStable (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) := hkp.2.1 _ hσ
  have hφ₂ : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂).IsStable (Desingularization.LogRegularModels.pullback A.space φ) := hkp.2.1 _ hφ
  have hσ₂I : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) := hσ₂.1.1
  have hφ₂I : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.pullback A.space φ) := hφ₂.1.1
  have hφ₂P : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) (Desingularization.LogRegularModels.pullback A.space φ) := hkp.2.2.1 _ ⟨hφ, fun R hR => (hset.2 R hR).1⟩
  have hpre := hkp.2.2.2.2.2.2 N E φ hset.1 hS.iso
  have hleo := hI.le_open (isOpenSubspace_self hV hW) hφ₂I hσ₂I
  have hone : Desingularization.LogRegularModels.normalizedBlowup F₂.X oneIdeal = F₂.X := normalizedBlowup_oneIdeal hB hV hI hN hW F₂.idl
  have hξ₂ := hS.xi
  obtain ⟨FP, cP, hXP, hlocP, ppP⟩ := hLE (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) oneIdeal {R ∈ F₂.X | pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R}
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_oneIdeal hSO _) (by show Desingularization.LogRegularModels.IsOpenSubspace _ (Desingularization.LogRegularModels.normalizedBlowup F₂.X oneIdeal); rw [hone]; exact hleo.1) ⟨ξ, hξ₂⟩
    (hleo.2 F₂.G F₂.inv hφ₂.1.2.1 hσ₂.1.2.1)
  have hkpP := hLK (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) oneIdeal FP cP ppP hlocP
  have hRP : ∀ R ∈ FP.X, R ∈ F₂.X ∧ Desingularization.LogRegularModels.pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R := fun R h => by
    rw [hXP] at h
    exact h
  have pself : ∀ J₂ : Desingularization.LogRegularModels.IdealSheaf k A.K, Desingularization.LogRegularModels.IsCoherentIdeal F₂.X J₂ → ∀ R ∈ FP.X, Desingularization.LogRegularModels.pullback F₂.X J₂ R = J₂ R :=
    fun J₂ hJ₂ R h => hI.pull_self hW hJ₂ (hRP R h).1
  have piP : ∀ R ∈ FP.X, FP.π R = F₂.π R := fun R h => by
    rw [hlocP.π_eq R h]
    exact hI.pull_self hW F₂.idl (hRP R h).1
  have pi₂ : ∀ R ∈ F₂.X, F₂.π R = A.uniformizerIdeal R := hkp.2.2.2.1
  have hunit₂ : ∀ R ∈ F₂.X, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R := hpre.2.1
  have hξP : ξ ∈ FP.X := by
    rw [hXP]
    exact hξ₂
  have hcodP := hkpP.1 m s (hkp.1 m s hcod hsm).1 (hkp.1 m s hcod hsm).2
  have hsh : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumHypotheses (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 (fun i => Desingularization.LogRegularModels.pullback F₂.X (Desingularization.LogRegularModels.pullback A.space (E (α i))))
      (Desingularization.LogRegularModels.pullback F₂.X (Desingularization.LogRegularModels.pullback A.space φ)) (Desingularization.LogRegularModels.pullback F₂.X (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l))) := by
    refine ⟨hξP, hne, hkpP.2.2.2.2.2.1 ξ hξ₂.1 hξP (hkp.2.2.2.2.2.1 ξ hξ hξ₂.1 hsst), hkpP.2.2.1 _ hφ₂P,
      ?_, ⟨hkpP.2.1 _ hσ₂, fun R hR => ?_⟩, fun R hR => ?_,
      fun i => hkpP.2.2.1 _ (hkp.2.2.1 _ ⟨hset.1.st (α i), fun R hR => (hset.2 R hR).2 (α i)⟩),
      ?_, Or.inl rfl, ?_, hUS.2 _ FP cP ppP hS.usnc hlocP⟩
    · rw [pself _ hφ₂I ξ hξP]
      exact (hunit₂ ξ hξ₂.1).2 ⟨hξ, hξφ⟩
    · obtain ⟨g, hg⟩ := hS.princ R (hRP R hR).1
      exact ⟨g, by rw [pself _ hσ₂I R hR, ← addIdeal_eq_left (hRP R hR).2 (spanIn_pullback _ _ _), hg]⟩
    · rw [pself _ hφ₂I R hR, pself _ hσ₂I R hR]
      exact (hRP R hR).2
    · intro R hR hle h1
      rw [pself _ hφ₂I R hR] at h1
      obtain ⟨hRX, hRφ⟩ := (hunit₂ R (hRP R hR).1).1 h1
      have hc := hcut R hRX hle hRφ fun ξ' r' hr hst hle' =>
        hS.pullbackNotSubsetProdClosure R (hRP R hR).1 ξ' (hdeep ξ' r' hr hst) hle' (hRP R hR).2
      refine cutWithBoundaryIdeals_congr ?_ (fun i => ?_) hc
      · show FP.π R = A.F.π R
        rw [piP R hR, pi₂ R (hRP R hR).1, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.uniformizerIdeal_eq_boundaryIdeal hI A hRX]
      · have hEi : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.pullback A.space (E (α i))) := (hkp.2.1 _ (hset.1.st (α i))).1.1
        show Desingularization.LogRegularModels.pullback F₂.X (Desingularization.LogRegularModels.pullback A.space (E (α i))) R = E (α i) R
        rw [pself _ hEi R hR, hI.pull_self hX (hset.1.st (α i)).1.1 hRX]
    · intro R hR h1
      rw [pself _ hσ₂I R hR] at h1
      refine ⟨isRegularWithNormalCrossings_congr ?_ (hS.regularNCOfPullbackProper R (hRP R hR).1 h1), rfl⟩
      show FP.π R = A.uniformizerIdeal R
      rw [piP R hR, pi₂ R (hRP R hR).1]
  obtain ⟨J, hJ, hJ1, hJsnc, hJmono⟩ :=
    hLS (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 m s _ _ _ hsh (by omega) hcodP.1 hcodP.2
  refine ⟨FP, cP, ppP, J, hXP, hlocP, hJ, ?_, ?_, ?_⟩
  · intro R hR h1
    exact hJ1 R hR (by rw [pself _ hφ₂I R hR]; exact h1)
  · intro R hR hle
    have hvP := hN.var FP.var hJ.1.1
    have hRl : BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hvP.1 hR
    obtain ⟨R₂, hR₂, hd⟩ := hvP.2.1.1 R hR
    have e1 : Desingularization.LogRegularModels.pullback FP.X FP.π R = Desingularization.LogRegularModels.pullback F₂.X F₂.π R :=
      ((hLF (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂) oneIdeal FP cP hlocP).2.2.2.1 R hRl ⟨R₂, hR₂, hd⟩).1
    have e2 : Desingularization.LogRegularModels.pullback F₂.X F₂.π R = A.uniformizerIdeal R :=
      ((hLF A I₂ F₂ c₂ hS.loc).2.2.2.1 R hRl ⟨R₂, (hRP R₂ hR₂).1, hd⟩).1
    exact isRegularWithNormalCrossings_congr (e1.trans e2).symm (hJsnc R hR hle)
  · intro R hR hsub
    have h := hJmono R hR (by rw [pself _ hσ₂I R hR, pself _ hφ₂I R hR]; exact hsub)
    exact isMonomialIdeal_congr (piP R hR).symm rfl h

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
