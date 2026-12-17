import Desingularization.SemistableReduction.SncBlowups.PartialPrincipalization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ClosureIdealProducts
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

structure _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.PartialPrincipalization (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K) (I₂ : Desingularization.LogRegularModels.IdealSheaf k A.K)
    (F₂ : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c₂ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F₂ F₂.X) (pp₂ : IsPrincipalUniformizer F₂) : Prop where
  st : A.IsStable I₂
  X_eq : F₂.X = Desingularization.LogRegularModels.normalizedBlowup A.space I₂
  loc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F₂ A.c c₂ I₂
  iso : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsIsoOffLocus A φ I₂
  usnc : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F₂ c₂ pp₂)
  split : ∀ R ∈ F₂.X, Desingularization.LogRegularModels.pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ∨ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R
  regularNCOfPullbackProper : ∀ R ∈ F₂.X, (1 : A.K) ∉ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R
  pullbackNotSubsetProdClosure : ∀ R ∈ F₂.X, ∀ ξ' ∈ l, R ≤ ξ' → ¬ Desingularization.LogRegularModels.pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R
  xi : ξ ∈ F₂.X ∧ Desingularization.LogRegularModels.pullback A.space φ ξ ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) ξ
  princ : ∀ R ∈ F₂.X, IsPrincipalAt (addIdeal (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ)) R

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.DeeperStrataConditions (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (l : List (Subalgebra k A.K)) : Prop :=
  ∀ ξ' ∈ l, ξ' ∈ A.space ∧ (1 : A.K) ∈ φ ξ' ∧ A.IsStable (closureIdeal ξ') ∧
    (∀ R ∈ A.space, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (closureIdeal ξ') R) ∧ ∀ R ∈ A.space, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_of_isSncOffLocus {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {N : ℕ} {E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K} (h : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsSncOffLocus A φ E)
    {R : Subalgebra k A.K} (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ φ R) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R := by
  obtain ⟨C, -, hC, -⟩ := h.loc R hR h1
  exact ⟨C, hC⟩

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.uniformizerIdeal_eq_boundaryIdeal (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) : A.uniformizerIdeal R = A.F.π R :=
  hI.pull_self A.F.var A.F.idl hR

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_partialPrincipalization (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k)
    (hMonomialIdealProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (hLR : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k) (hLE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hUS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.UnitRadiusSncOfLocalization k) (hLK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (hset : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsPrincipalSncOffLocus A φ E) (hl : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ) (hξl : ∀ ξ' ∈ l, ¬ ξ ≤ ξ') :
    ∃ (I₂ : Desingularization.LogRegularModels.IdealSheaf k A.K) (F₂ : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c₂ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F₂ F₂.X) (pp₂ : IsPrincipalUniformizer F₂), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂ := by
  have hX := A.F.var
  have hσ : A.IsStable (listProdClosureIdeal l) := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_listProdClosureIdeal hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hmm : A.IsStable (addIdeal (listProdClosureIdeal l) φ) := ((hSO A.K A.j A.F A.c).2 _ _ hσ hφ).1
  have hmmI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (addIdeal (listProdClosureIdeal l) φ) := hmm.1.1
  obtain ⟨I₂, hI₂, hover, hres, hkeep, -⟩ := hLR A _ hmm
  have hv1 := hN.var hX hmmI
  have hv2 := hN.var hX hI₂.1.1
  have hW2 : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) := hv2.1
  have iso : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsIsoOffLocus A φ I₂ := by
    intro R hR h1
    have hsub : addIdeal (listProdClosureIdeal l) φ R ⊆ R := subset_of_isCoherentIdeal hI hV hX hmmI hR
    have hR1 : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (addIdeal (listProdClosureIdeal l) φ) := (hN.of_princ hX hmmI hR).2
      ⟨1, eq_spanIn_one_of_one_mem hsub (spanIn_eq_of_isCoherentIdeal hI hV hX hmmI hR) (one_mem_addIdeal_right h1)⟩
    exact hkeep R hR1 (isRegularWithNormalCrossings_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.uniformizerIdeal_eq_boundaryIdeal hI A hR) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_of_isSncOffLocus hset.1 hR h1))
  have hinv : A.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) := hv2.2.2.2 A.F.G A.F.inv hI₂.1.2.1
  obtain ⟨F₂, c₂, hX₂, hloc, pp₂⟩ := hLE A I₂ (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) hI₂ (isOpenSubspace_self hV hW2) ⟨ξ, iso ξ hξ hξφ⟩ hinv
  have hoverX : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) A.space := liesOver_trans hover hv1.2.1.1
  have hkp := hLK A I₂ F₂ c₂ pp₂ hloc
  have hσ2 : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) := (hkp.2.1 _ hσ).1.1
  have hφ2 : Desingularization.LogRegularModels.IsCoherentIdeal F₂.X (Desingularization.LogRegularModels.pullback A.space φ) := (hkp.2.1 _ hφ).1.1
  rw [hX₂] at hσ2 hφ2
  have hprinc : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂, IsPrincipalAt (addIdeal (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ)) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := ((hN2.over_iff hX hmmI (fun R' h => isPoint_of_mem hV hW2 h) hoverX).2 hover) R hR
    exact ⟨g, by rw [← (hI.pull_ops hX hRl ⟨R₀, hR₀, hd⟩).2.1]; exact hg⟩
  refine ⟨I₂, F₂, c₂, pp₂, ⟨hI₂, hX₂, hloc, iso, hUS.1 A _ I₂ F₂ c₂ pp₂ hmm hloc hover hres, ?_, ?_, ?_, ?_,
    fun R hR => hprinc R (by rw [← hX₂]; exact hR)⟩⟩
  · intro R hR
    rw [hX₂] at hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := hprinc R hR
    obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_of_isCoherentIdeal hI hV hX hφ.1.1 hR₀
    have hfR : f ∈ Desingularization.LogRegularModels.pullback A.space φ R := by
      rw [hI.pull_at hX hR₀ hRl hd]; exact subset_spanIn _ hf
    have hg0 : g ≠ 0 := by
      rintro rfl
      have : f ∈ Desingularization.LogRegularModels.spanIn R ({0} : Set A.K) := by rw [← hg]; exact subset_spanIn _ (Or.inr hfR)
      unfold Desingularization.LogRegularModels.spanIn at this
      rw [Submodule.span_singleton_eq_bot.2 rfl] at this
      exact hf0 this
    obtain ⟨t, ht, -, he⟩ := hB.gen_of_princ hRl hg0 hg
    rcases ht with ht | ht
    · left
      calc Desingularization.LogRegularModels.pullback A.space φ R ⊆ addIdeal (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ) R := fun x hx => subset_spanIn _ (Or.inr hx)
        _ = Desingularization.LogRegularModels.spanIn R {t} := he
        _ ⊆ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R := spanIn_subset_of_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (spanIn_pullback _ _ _)
    · right
      calc Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) R ⊆ addIdeal (Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ) R := fun x hx => subset_spanIn _ (Or.inl hx)
        _ = Desingularization.LogRegularModels.spanIn R {t} := he
        _ ⊆ Desingularization.LogRegularModels.pullback A.space φ R := spanIn_subset_of_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (spanIn_pullback _ _ _)
  · intro R hR h1
    rw [hX₂] at hR
    obtain ⟨R₁, hR₁, hd₁⟩ := hover R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := hv1.2.1.1 R₁ hR₁
    have hRl : BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    have h0 : (1 : A.K) ∉ listProdClosureIdeal l R₀ := by
      intro h; apply h1
      rw [hI.pull_at hX hR₀ hRl (dominates_trans hd₁ hd₀)]; exact subset_spanIn _ h
    obtain ⟨ξ', hξ', hle⟩ := exists_le_of_one_not_mem_listProdClosureIdeal l h0
    have hsnc : Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R₀ := (hl ξ' hξ').2.2.2.2 R₀ hR₀ hle
    obtain ⟨-, -, c3, c4, c5, -⟩ := hMonomialIdealProperties A
    have hmono : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (addIdeal (listProdClosureIdeal l) φ) R₀ :=
      (c4 R₀ hR₀ _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_listProdClosureIdeal hSO hMonomialIdealProperties A l hR₀ fun ξ'' h => (hl ξ'' h).2.2.2.1 R₀ hR₀ hsnc)
        (c5 φ hφ.1 R₀ hR₀ (hset.2 R₀ hR₀).1)).2.1
    have hgood := (c3 _ hmm.1 R₀ hR₀ (isLogRegular_of_isRegularWithNormalCrossings hsnc) hmono).2 R₁ hR₁ hd₀
    exact hres R hR R₁ hR₁ hd₁ hgood
  · intro R hR ξ' hξ' hle hsub
    rw [hX₂] at hR
    obtain ⟨hξ'X, hξ'φ, -⟩ := hl ξ' hξ'
    have hξ'2 : ξ' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂ := iso ξ' hξ'X hξ'φ
    have e1 := hI.gen hW2 hφ2 hR hξ'2 hle
    have e2 := hI.gen hW2 hσ2 hR hξ'2 hle
    have h1 : (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space (listProdClosureIdeal l) ξ' := by
      rw [e2]; refine spanIn_mono hsub ?_
      rw [← e1, hI.pull_self hX hφ.1.1 hξ'X]; exact hξ'φ
    rw [hI.pull_self hX hσ.1.1 hξ'X] at h1
    exact one_not_mem_nonUnits ξ' (listProdClosureIdeal_subset_nonUnits hB l hξ' (isLocalSubalgebra_of_mem hB hV hX hξ'X) h1)
  · refine ⟨by rw [hX₂]; exact iso ξ hξ hξφ, ?_⟩
    rw [hI.pull_self hX hφ.1.1 hξ, hI.pull_self hX hσ.1.1 hξ]
    have h1 := one_mem_listProdClosureIdeal l (R := ξ) hξl
    intro x hx
    have hx' : x ∈ (ξ : Set A.K) := subset_of_isCoherentIdeal hI hV hX hφ.1.1 hξ hx
    rw [eq_spanIn_one_of_one_mem (listProdClosureIdeal_subset l ξ) (spanIn_eq_of_isCoherentIdeal hI hV hX hσ.1.1 hξ) h1, spanIn_singleton_one]
    exact hx'

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
