import Foliation.AllRanks.Global.FieldCriterion.BlowupChainFacts

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem spanIn_subset_of_subset {R : Subalgebra k L} {T : Set L} (hT : T ⊆ (R : Set L)) : spanIn R T ⊆ (R : Set L) := by
  intro x hx
  unfold spanIn at hx
  have key : Submodule.span R T ≤ LinearMap.range (Algebra.linearMap R L) := by
    rw [Submodule.span_le]
    intro y hy
    exact ⟨⟨y, hT hy⟩, rfl⟩
  obtain ⟨z, hz⟩ := key hx
  rw [← hz]
  exact z.2

theorem pull_subset_self {W : Model k L} {J : IdealSheaf k L} (hJ : ∀ R₀ ∈ W, J R₀ ⊆ (R₀ : Set L)) (R : Subalgebra k L) :
    pullback W J R ⊆ (R : Set L) := by
  apply spanIn_subset_of_subset
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 (hJ R₀ hR₀ hf)

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
section Eff

variable {K : IntermediateField k E}

theorem isEffective_pullback {W V' : Model k K} {La : DivisorList k K} (h : La.IsEffective W) : (La.pullback W).IsEffective V' :=
  fun a R _ => pull_subset_self (fun R₀ hR₀ => h a R₀ hR₀) R

theorem isEffective_concat {V : Model k K} {La La' : DivisorList k K} (h1 : La.IsEffective V) (h2 : La'.IsEffective V) :
    (DivisorList.concat La La').IsEffective V := by
  intro a
  change Fin (La.length + La'.length) at a
  refine Fin.addCases (fun b => ?_) (fun c => ?_) a
  · intro R hR
    show Fin.append La.divisor La'.divisor (Fin.castAdd La'.length b) R ⊆ _
    rw [Fin.append_left]
    exact h1 b R hR
  · intro R hR
    show Fin.append La.divisor La'.divisor (Fin.natAdd La.length c) R ⊆ _
    rw [Fin.append_right]
    exact h2 c R hR

end Eff

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isEffective_resolvedList_of_isEffective (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hEff : La.IsEffective V) : (resolvedList V La Mb af S).IsEffective (S.coarseSpace S.length) := by
  have : IsAlgClosed k := h0.1
  obtain ⟨-, hX, -⟩ := hCP
  obtain ⟨-, -, -, -, h1p, -⟩ := hS
  have hY : (listOnBlowup V La Mb).IsEffective (normalizedBlowup V af) := isEffective_concat (isEffective_pullback hEff) hD.2.2.2.2
  have hX' : (exceptionalList S).IsEffective (S.coarseSpace S.length) := by
    intro i R _
    apply pull_subset_self
    intro R₀ hR₀
    have hi : i.val < S.length := i.isLt
    obtain ⟨W', hW', hYW'⟩ := (h1p.1 i.val (le_of_lt hi)).1
    have hv : IsNormalVariety (S.coarseSpace i.val) := isNormalVariety_of_openIn_model hX hW' hYW' ⟨R₀, hR₀⟩
    have hc : IsCoherentIdeal (S.coarseSpace i.val) (S.coarseIdeal i.val) := (h1p.2 i.val hi).2.1
    have hvOpen : IsOpenSubspace (S.coarseSpace i.val) (S.coarseSpace i.val) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
    exact ((ChartProperties.idealSheafAxioms k).at_pt hvOpen hc hR₀).1
  exact isEffective_concat (isEffective_pullback hY) hX'

end Foliation.AllRanks.Global.FieldCriterion
