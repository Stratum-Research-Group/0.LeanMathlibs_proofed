import Foliation.AllRanks.Global.ListedStructures.ListedStructureUnionAssembly
import Foliation.AllRanks.Global.ListedStructures.PushforwardIdealIsCoherent
import Foliation.AllRanks.Global.FieldCriterion.FrameBetaIsIdeal

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section Frame
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem effectiveList_isEffectiveOn : ListedEffectiveListIsOn K F X π := by
  intro hS ff V La hLP hEff
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := FieldCriterion.frameReducedIdealIsIdeal_holds k E K F X π hS ff
  obtain ⟨⟨W', hW'⟩, hmem⟩ := hLP.1
  have key : ∃ W'' : Model k K, IsNormalVariety W'' ∧ IsOpenSubspace V W'' ∧ LiesOver W'' ff.model := by
    rcases ff.residualLocus.eq_empty_or_nonempty with hB | hB
    · obtain ⟨-, hop⟩ := hW'.2 hB
      exact ⟨ff.model, hW, ⟨fun R hR => ff.isOpenIn_adaptedNbhd.1 (hop.1 hR), hop.2⟩, fun R _ => ⟨R, ‹_›, dominates_refl R⟩⟩
    · obtain ⟨⟨J, hJ, rfl⟩, hop, -⟩ := hW'.1 hB
      exact ⟨normalizedBlowup ff.model J, ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1, hop, fun R hR => exists_dominates_of_mem_nbl hR⟩
  obtain ⟨W'', hW''v, hVop, hOv⟩ := key
  have hVself : IsOpenSubspace V V := ⟨subset_rfl, hVop.2⟩
  have hOV : LiesOver V ff.model := fun R hR => hOv R (hVop.1 hR)
  have hπV : IsCoherentIdeal V (pullback ff.model ff.β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW hVself hOV hβ).1
  intro i
  obtain ⟨hC, hZ, he⟩ := hmem i
  have hDI : IsCoherentIdeal V (La.divisor i) := isCoherentIdeal_of_isCartierOn_effective hC (fun R hR => hEff i R hR)
  refine ⟨hDI, ?_, ?_, he⟩
  · rcases V.eq_empty_or_nonempty with hE | hNe
    · intro R hR; rw [hE] at hR; exact absurd hR (Set.notMem_empty _)
    · have hVv : IsNormalVariety V := isVarietyOfIsOpen k _ V W'' hW''v hVop hNe
      refine Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) hVv hDI hπV ?_
      intro R hR h1
      have hz : IsDivisorZeroAt (La.divisor i) R := hZ R hR (not_not.2 h1)
      show (1 : K) ∈ La.divisor i R
      rw [hz]; exact Submodule.subset_span (Set.mem_singleton 1)
  · intro R hR
    obtain ⟨A, -, hRA, -, h, -, hDh⟩ := hC R hR
    exact ⟨⟨h, hDh R hRA⟩, hEff i R hR⟩

end Frame

end Foliation.AllRanks.Global.ListedStructures
