import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ClosureIdealProduct
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.InvariantMonomialization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
import Desingularization.SemistableReduction.SncBlowups.PartialPrincipalization
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

def DeeperStrataHypotheses {kk : Type u} [Field kk] (A : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk A.K) (l : List (Subalgebra kk A.K)) : Prop :=
  ∀ ξ' ∈ l, ξ' ∈ A.space ∧ (1 : A.K) ∈ φ ξ' ∧ A.IsStableIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ') ∧
    (∀ R ∈ A.space, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ') R) ∧ ∀ R ∈ A.space, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R

structure SeparatingBlowupProperties {kk : Type u} [Field kk] (A : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk A.K) (l : List (Subalgebra kk A.K)) (ξ : Subalgebra kk A.K)
    (J₂ : Desingularization.LogRegularModels.IdealSheaf kk A.K) : Prop where
  st : A.IsStableIdeal J₂
  sig : A.IsStableIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l)
  iso : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J₂
  ovr : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space J₂) A.space
  sncN : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J₂, ∀ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.piIdeal R'
  princ : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J₂, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ)) R
  split : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J₂, Desingularization.LogRegularModels.pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R ∨ Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R ⊆ Desingularization.LogRegularModels.pullback A.space φ R
  regularNCOfPullbackProper : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J₂, (1 : A.K) ∉ Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.piIdeal R
  pullbackNotSubsetProdClosure : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J₂, ∀ ξ' ∈ l, R ≤ ξ' → ¬ Desingularization.LogRegularModels.pullback A.space φ R ⊆ Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R
  xi : ξ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J₂ ∧ Desingularization.LogRegularModels.pullback A.space φ ξ ⊆ Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) ξ

theorem exists_separatingBlowupProperties (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (A : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk A.K) (l : List (Subalgebra kk A.K)) (ξ : Subalgebra kk A.K)
    (hset : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.SncBoundaryPrincipalSetting A φ E) (hl : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DeeperStrataHypotheses A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ) (hξl : ∀ ξ' ∈ l, ¬ ξ ≤ ξ') :
    ∃ J₂ : Desingularization.LogRegularModels.IdealSheaf kk A.K, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeparatingBlowupProperties A φ l ξ J₂ := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have hN2 := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties kk
  have hSO := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stableUnderAddMulPow kk p 0 hE
  have hMonomialIdealProps := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.monomialIdealProperties kk p 0 hE
  have hX := A.F.var
  have hσ : A.IsStableIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) := by
    have : ∀ l' : List (Subalgebra kk A.K), (∀ x ∈ l', A.IsStableIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal x)) → A.IsStableIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l') := by
      intro l'
      induction l' with
      | nil => exact fun _ => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.oneIdealStableModelEq p kk A).1
      | cons x t ih =>
        exact fun h => ((hSO A.K A.j A.F A.c).2 _ _ (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))).2.1
    exact this l fun ξ' h => (hl ξ' h).2.2.1
  obtain ⟨-, -, c3, c4, c5, -⟩ := hMonomialIdealProps A
  have hmono1 : ∀ R ∈ A.space, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R := by
    intro R hR
    have hπ := c5 _ (hSO A.K A.j A.F A.c).1.1 R hR (A.pp R hR)
    rw [← Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.powIdeal_zero A.F.π]
    exact (c4 R hR _ _ hπ hπ).2.2 0
  have hσmono : ∀ R ∈ A.space, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R := by
    intro R hR hs
    have : ∀ l' : List (Subalgebra kk A.K), (∀ x ∈ l', Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal x) R) → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l') R := by
      intro l'
      induction l' with
      | nil => exact fun _ => hmono1 R hR
      | cons x t ih =>
        exact fun h => (c4 R hR _ _ (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))).1
    exact this l fun ξ' h => (hl ξ' h).2.2.2.1 R hR hs
  have hφ : A.IsStableIdeal φ := hset.1.phi
  have hmm : A.IsStableIdeal (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) φ) := ((hSO A.K A.j A.F A.c).2 _ _ hσ hφ).1
  have hmmI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) φ) := hmm.1.1
  obtain ⟨I₂, hI₂, hover, hres, hkeep⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logResolutionExists p kk A _ hmm
  have hv1 := hN.var hX hmmI
  have hv2 := hN.var hX hI₂.1.1
  have hW2 : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) := hv2.1
  have hpi : ∀ R ∈ A.space, A.piIdeal R = A.F.π R := fun R hR => hI.pull_self hX A.F.idl hR
  have iso : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂ := by
    intro R hR h1
    have hsub : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) φ R ⊆ R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_of_isCoherentIdeal hI hV hX hmmI hR
    have hR1 : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) φ) := (hN.of_princ hX hmmI hR).2
      ⟨1, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.eq_spanIn_one_of_one_mem hsub (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_eq_of_isCoherentIdeal hI hV hX hmmI hR) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.one_mem_addIdeal_right h1)⟩
    obtain ⟨C, -, hC, -⟩ := hset.1.loc R hR h1
    exact hkeep R hR1 (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_congr (hpi R hR) ⟨C, hC⟩)
  have hoverX : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) A.space := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.liesOver_trans hover hv1.2.1.1
  have hσ2 : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) (Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l)) := (hI.pull_idl hX (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hoverX hσ.1.1).1
  have hφ2 : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) (Desingularization.LogRegularModels.pullback A.space φ) := (hI.pull_idl hX (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hoverX hφ.1.1).1
  have hsncN : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂, ∀ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.piIdeal R' := by
    intro R' hR' R hR hd hsnc
    obtain ⟨R₁, hR₁, hd₁⟩ := hover R' hR'
    obtain ⟨R₀, hR₀, hd₀⟩ := hv1.2.1.1 R₁ hR₁
    obtain rfl : R₀ = R := hV.dom_eq hX hR₀ hR (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLocalSubalgebra_of_mem hB hV hW2 hR') (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_trans hd₁ hd₀) hd
    have hmono : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) φ) R₀ :=
      (c4 R₀ hR₀ _ _ (hσmono R₀ hR₀ hsnc) (c5 φ hφ.1 R₀ hR₀ (hset.2 R₀ hR₀).1)).2.1
    exact hres R' hR' R₁ hR₁ hd₁ ((c3 _ hmm.1 R₀ hR₀ (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLogRegular_of_isRegularWithNormalCrossings hsnc) hmono).2 R₁ hR₁ hd₀)
  have hprinc : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ)) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := ((hN2.over_iff hX hmmI (fun R' h => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isPoint_of_mem hV hW2 h) hoverX).2 hover) R hR
    exact ⟨g, by rw [← (hI.pull_ops hX hRl ⟨R₀, hR₀, hd⟩).2.1]; exact hg⟩
  refine ⟨I₂, ⟨hI₂, hσ, iso, hoverX, hsncN, hprinc, ?_, ?_, ?_, ?_⟩⟩
  · intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := hprinc R hR
    obtain ⟨f, hf, hf0⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_ne_zero_mem_of_isCoherentIdeal hI hV hX hφ.1.1 hR₀
    have hfR : f ∈ Desingularization.LogRegularModels.pullback A.space φ R := by
      rw [hI.pull_at hX hR₀ hRl hd]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ hf
    have hg0 : g ≠ 0 := by
      rintro rfl
      have : f ∈ Desingularization.LogRegularModels.spanIn R ({0} : Set A.K) := by rw [← hg]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ (Or.inr hfR)
      unfold Desingularization.LogRegularModels.spanIn at this
      rw [Submodule.span_singleton_eq_bot.2 rfl] at this
      exact hf0 this
    obtain ⟨t, ht, -, he⟩ := hB.gen_of_princ hRl hg0 hg
    rcases ht with ht | ht
    · left
      calc Desingularization.LogRegularModels.pullback A.space φ R ⊆ Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ) R := fun x hx => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ (Or.inr hx)
        _ = Desingularization.LogRegularModels.spanIn R {t} := he
        _ ⊆ Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_of_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_pullback _ _ _)
    · right
      calc Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R ⊆ Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l)) (Desingularization.LogRegularModels.pullback A.space φ) R := fun x hx => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ (Or.inl hx)
        _ = Desingularization.LogRegularModels.spanIn R {t} := he
        _ ⊆ Desingularization.LogRegularModels.pullback A.space φ R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_of_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_pullback _ _ _)
  · intro R hR h1
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLocalSubalgebra_of_mem hB hV hW2 hR
    have h0 : (1 : A.K) ∉ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l R₀ := by
      intro h; apply h1
      rw [hI.pull_at hX hR₀ hRl hd]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ h
    obtain ⟨ξ', hξ', hle⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_le_of_one_not_mem_listProdClosureIdeal l h0
    exact hsncN R hR R₀ hR₀ hd ((hl ξ' hξ').2.2.2.2 R₀ hR₀ hle)
  · intro R hR ξ' hξ' hle hsub
    obtain ⟨hξ'X, hξ'φ, -⟩ := hl ξ' hξ'
    have hξ'2 : ξ' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂ := iso ξ' hξ'X hξ'φ
    have e1 := hI.gen hW2 hφ2 hR hξ'2 hle
    have e2 := hI.gen hW2 hσ2 hR hξ'2 hle
    have h1 : (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) ξ' := by
      rw [e2]; refine Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_mono hsub ?_
      rw [← e1, hI.pull_self hX hφ.1.1 hξ'X]; exact hξ'φ
    rw [hI.pull_self hX hσ.1.1 hξ'X] at h1
    exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.one_not_mem_nonUnits ξ' (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal_subset_nonUnits hB l hξ' (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLocalSubalgebra_of_mem hB hV hX hξ'X) h1)
  · refine ⟨iso ξ hξ hξφ, ?_⟩
    rw [hI.pull_self hX hφ.1.1 hξ, hI.pull_self hX hσ.1.1 hξ]
    have h1 := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.one_mem_listProdClosureIdeal l (R := ξ) hξl
    intro x hx
    have hx' : x ∈ (ξ : Set A.K) := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_of_isCoherentIdeal hI hV hX hφ.1.1 hξ hx
    rw [Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.eq_spanIn_one_of_one_mem (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal_subset l ξ) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_eq_of_isCoherentIdeal hI hV hX hσ.1.1 hξ) h1, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_singleton_one]; exact hx'

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
