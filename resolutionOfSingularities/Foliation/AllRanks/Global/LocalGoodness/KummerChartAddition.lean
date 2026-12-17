import Foliation.AllRanks.Global.LocalGoodness.EmptyListStart
import Foliation.AllRanks.Global.LocalGoodness.InvertiblePi
import Foliation.AllRanks.Global.KummerCharts.KummerChartComparison

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem kummerField_empty_le (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h₀ : Fin 0 → E)
    (e₀ : Fin 0 → ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    KummerCharts.kummerField K G m h₀ e₀ ≤ KummerCharts.kummerField K G m h e := by
  have hsub : KummerCharts.kummerExtension K G m h₀ e₀ ≤
      KummerCharts.kummerExtension K G m h e := by
    rw [KummerCharts.kummerExtension, IntermediateField.adjoin_le_iff]
    rintro x (⟨i, hi⟩ | ⟨a, -⟩)
    · exact KummerCharts.frameRoot_mem_kummerExtension K _ _ _ _ i hi
    · exact a.elim0
  intro x hx
  exact hsub hx

theorem mem_adaptedNbhd_of_not_isOverResidualLocus (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {R : Subalgebra k K} (hR : R ∈ V) (hnot : ¬ ff.IsOverResidualLocus R) : R ∈ ff.Vξ := by
  obtain ⟨W', h1, h2⟩ := hV
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · exact (h2 hB).2.1 hR
  · exact (h1 hB).2.2 R hR hnot

theorem isGoodProjectiveAdmissibleCover_frameKummerChart_off_residualLocus (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hKD : TrivializedAffineKummerData K F X π)
    (hk2 : ∀ (A : Subalgebra k E) (P : Set E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
      (e : Fin t → ℕ), KummerCharts.KummerChartIsAdmissibleCover K A P G m h e)
    (hL5 : EmptyListIsListedPiece K F X π) (hg1 : GoodStarFinerCover K F X π) : KummerChartGoodStarOffBoundary K F X π := by
  intro hS ff V La A h hL htr hnotB
  have hAξ : spec A ⊆ ff.Vξ := fun R hR => mem_adaptedNbhd_of_not_isOverResidualLocus ff hL.1 (htr.2.1 hR) (hnotB R hR)
  have hO : IsOpenSubspace (spec A) ff.Vξ := ⟨hAξ, fun R hR => ⟨A, htr.1, hR, subset_rfl⟩⟩
  have hL0 : IsFrameList ff (spec A) (DivisorList.empty : DivisorList k K) :=
    isFrameList_empty ff (isFrameOpen_of_subset_adaptedNbhd K F X π hS ff _ hO)
  have htr0 : IsTrivializedAffine (spec A) (DivisorList.empty : DivisorList k K) A Fin.elim0 :=
    isTrivializedAffine_empty htr.1 subset_rfl
  have hgood1 := (hL5 hS ff (spec A) hO).2 A Fin.elim0 htr0
  have hKD1 := hKD hS ff (spec A) DivisorList.empty A Fin.elim0 hL0 htr0
  have hKD2 := hKD hS ff V La A h hL htr
  have hadm1 := hk2 (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.elim0 : Fin 0 → K))
    (DivisorList.empty : DivisorList k K).order hKD1 (piGens_subset K X π A)
  have hadm2 := hk2 (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hKD2 (piGens_subset K X π A)
  let N : InvariantIdeals.EtaleNeighborhood K V := ⟨A, Statement.mapToExtension K A, htr.1, htr.2.1, le_refl _, InvariantIdeals.isEtaleInclusion_refl _, hKD2.isIntegrallyClosed⟩
  have hle : frameKummerChart ff A DivisorList.empty Fin.elim0 ≤ frameKummerChart ff A La h := fun x hx =>
    ⟨hx.1, kummerField_empty_le K (toEFamily ff.equations) ff.rootDegree _ _ (toEFamily h) La.order hx.2⟩
  have hfrac : InvariantIdeals.fractionFieldIn (frameKummerChart ff A DivisorList.empty Fin.elim0) ≤ InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h) :=
    IntermediateField.adjoin_le_iff.2 (fun x hx =>
      (IntermediateField.subset_adjoin k ((frameKummerChart ff A La h : Subalgebra k E) : Set E) (hle hx) :
        x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h)))
  exact (hg1 hS V (pull_invertible_of_isFrameOpen hS ff hL.1) N _ _ hadm1 hadm2 hfrac hgood1).1

end Foliation.AllRanks.Global.LocalGoodness
