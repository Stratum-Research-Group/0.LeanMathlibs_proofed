import Foliation.AllRanks.Global.FieldCriterion.ResidueFieldCondition

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def InvariantSubringHasGoodCover : Prop :=
  FoliationSetting K F X π → ∀ (Y : Model k K), (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (Bx : Subalgebra k E) (Sx : Subgroup (E ≃ₐ[K] E)) (A₀ : Subalgebra k K) (g : E),
    (∀ a : K, (a : E) ∈ Stages.fracE Bx) →
    (∀ P : Ideal (Stages.fixedSubalgebra K Bx Sx), P.IsPrime →
      Stages.EtaleOverCoarseAt K Y (Stages.fixedSubalgebra K Bx Sx) (Stages.idealSet P)) →
    Stages.IsAdmissibleCoverE K X π (Stages.fixedSubalgebra K Bx Sx) Bx → goodAdmissibleCoverFn K F X π Bx →
    IsAffineChart A₀ → spec A₀ ⊆ Y → g ∈ Stages.fixedSubalgebra K Bx Sx → g ≠ 0 →
    Statement.mapToExtension K A₀ ≤ Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g →
    Stages.IsEtaleOver (Statement.mapToExtension K A₀) (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) →
    IsIntegrallyClosed (Stages.fixedSubalgebra K Bx Sx) ∧ (Stages.fixedSubalgebra K Bx Sx).FG ∧
    K ≤ InvariantIdeals.fractionFieldIn (Stages.fixedSubalgebra K Bx Sx) ∧
    ∃ P : Set E, P ⊆ Stages.fixedSubalgebra K Bx Sx ∧ (∃ f ∈ P, f ≠ 0) ∧
      InvariantIdeals.IsGoodAdmissibleCover K F (Stages.fixedSubalgebra K Bx Sx) Bx P ∧
      ∀ C : Subalgebra k E, Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g ≤ C →
        spanIn C P = spanIn C (InvariantIdeals.sectionsOnPiece K (pullback X π) A₀)

theorem invariantLocalizationHasGoodCover_of_invariantSubringHasGoodCover (hL6d : InvariantIdeals.EtaleBaseChangeGoodCoverStable.{u}) (hBase : InvariantSubringHasGoodCover K F X π) : InvariantLocalizationHasGoodCover K F X π := by
  intro h0 Y hY Bx Sx A₀ g hKB hEOC hAdm hG hA₀ hA₀Y hgA hg0 hle hEtS
  haveI : IsAlgClosed k := h0.1
  haveI : CharZero k := h0.2.1
  haveI : IsAlgClosed E := h0.2.2.1
  have hKE : Algebra.IsAlgebraic K E := h0.2.2.2.1
  obtain ⟨hn1, hfg, hK1, P, hPA, hPne, hcov, hspan⟩ :=
    hBase h0 Y hY Bx Sx A₀ g hKB hEOC hAdm hG hA₀ hA₀Y hgA hg0 hle hEtS
  have hEt1 : InvariantIdeals.IsEtaleOver (Stages.fixedSubalgebra K Bx Sx) (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) :=
    isEtaleOver_awayIn_self _ hgA hg0
  have hn2 : IsIntegrallyClosed (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) := by
    letI := (Subalgebra.inclusion (KummerCharts.le_awayIn (Stages.fixedSubalgebra K Bx Sx) g)).toRingHom.toAlgebra
    haveI := KummerCharts.awayIn_isLocalization (Stages.fixedSubalgebra K Bx Sx) g hgA hg0
    have hg0A : (⟨g, hgA⟩ : Stages.fixedSubalgebra K Bx Sx) ≠ 0 := fun h => hg0 (congrArg Subtype.val h :)
    exact isIntegrallyClosed_of_isLocalization (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g)
      (Submonoid.powers (⟨g, hgA⟩ : Stages.fixedSubalgebra K Bx Sx)) (powers_le_nonZeroDivisors_of_noZeroDivisors hg0A)
  obtain ⟨-, hgood, -, -⟩ := hL6d k E K hKE F (Stages.fixedSubalgebra K Bx Sx) Bx P hfg hK1 hPA hPne hcov P hPA
    (fun f hf => ⟨1, by rw [pow_one]; exact Submodule.subset_span hf⟩) _ hEt1 hn2
  have hA''le : InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g ≤
      InvariantIdeals.normalizationIn (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g)
        (InvariantIdeals.fractionFieldIn (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) ⊔ InvariantIdeals.fractionFieldIn Bx) :=
    InvariantIdeals.le_normalizationIn _ _ le_sup_left
  have hP : P ⊆ InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g := fun y hy => KummerCharts.le_awayIn _ g (hPA hy)
  have hP' : InvariantIdeals.sectionsOnPiece K (pullback X π) A₀ ⊆ InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g :=
    fun y hy => hle (piGens_subset K X π A₀ hy)
  refine ⟨hn2, _, isGoodAdmissibleCover_congr_spanIn K F hP hP' (hspan _ le_rfl) (hspan _ hA''le) hgood, ?_⟩
  unfold InvariantIdeals.fractionFieldIn
  rw [IntermediateField.adjoin_le_iff]
  intro y hy
  exact (Algebra.mem_inf.1 hy).2

theorem lastStepBlowupAndListed_of_invariantSubringHasGoodCover (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π)
    (hL0a : ListedPieceOfGoodStarCover K F X π) (hL1i : ChartFieldKummerForm K F X π) (hL6d : InvariantIdeals.EtaleBaseChangeGoodCoverStable.{u})
    (hBase : InvariantSubringHasGoodCover K F X π) (hRef : CommonEtaleRefinement K F X π) (ff : FrameData K F X π) {V : Model k K}
    {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S ∧ ResolvedListIsListedPiece K F X π ff V La af Mb S :=
  ⟨lastStepNormalizedBlowup_of_invariantLocalizationHasGoodCover_of_isKummerChartSystem K F X π h0 hKD (invariantLocalizationHasGoodCover_of_invariantSubringHasGoodCover K F X π hL6d hBase) ff hD hK hCP hS,
    lastStepListedPiece_of_commonEtaleRefinement K F X π h0 hKD hL2 hL0a hL1i hL6d (invariantLocalizationHasGoodCover_of_invariantSubringHasGoodCover K F X π hL6d hBase) hRef ff hD hK hCP hS⟩

end Foliation.AllRanks.Global.FieldCriterion
