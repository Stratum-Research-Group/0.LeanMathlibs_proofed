import Foliation.Curves.GlobalStep.NormalisedValuationLemmas
import Foliation.Curves.GlobalStep.IdealClosureToModel
import Foliation.Curves.GlobalStep.PreGoodOpenSets

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem isDeltaLocalEquation_unit_of_not_mem_preimageNonGoodLocus (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) {m : ℕ} {R : Subalgebra k K} (hRW : R ∈ W)
    (hnZ : R ∉ preimageNonGoodLocus D X W) {G : K} (hGe : IsDeltaLocalEquation D X W m R G) : G ∈ R ∧ G⁻¹ ∈ R := by
  have := perfectBaseField_of_charZero' k
  have hWv := isVariety_of_isPrincipalizingBlowupModel hX.1 hW
  have hG0 := hGe.1
  obtain ⟨OX, hOX, hdOX⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hRW
  have hlc : InLogCanonicalLocus k D OX := by by_contra hn; exact hnZ ⟨hRW, OX, hOX, hdOX, hn⟩
  have h1OX : (1 : K) ∈ nonGoodLocusIdeal D X OX := by by_contra hn; exact ((hX.2.2.1 OX hOX).2 hn) hlc
  have key : ∀ ξ ∈ spec R, IsDiscreteValuationRing ξ → G ∈ ξ ∧ G⁻¹ ∈ ξ := by
    intro ξ hξ hdvr
    have hξW : ξ ∈ W ∧ R ≤ ξ := ((ChartProperties.normalVarietyProperties k).gen hWv hRW).1 hξ
    obtain ⟨Aξ, hAξ, hξA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hξW.1
    obtain ⟨hloc, -, hfrac, -, hfr, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt ⟨Aξ, hAξ, hξA⟩
    have := hfr
    have := hdvr
    have hisval := (ChartProperties.krullProperty k).val hfrac hdvr
    obtain ⟨ν, hν⟩ := exists_isNormalizedValuationOf_of_dvr_valuationRing ξ hisval
    have hPD : IsPrimeDivisorPoint W ξ := ⟨hξW.1, IsDiscreteValuationRing.ringKrullDim_eq_one ξ⟩
    obtain ⟨R₀, hR₀, hdR₀⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hξW.1
    have hmono : OX ≤ R₀ := centre_mono_of_le hX.1 hξW.2 hloc hOX hR₀ hdOX hdR₀
    have hlc0 : InLogCanonicalLocus k D R₀ := by
      by_contra hn
      apply (hX.2.2.1 R₀ hR₀).1 hn
      rw [(ChartProperties.idealSheafAxioms k).gen hX.1 hX.2.1 hOX hR₀ hmono]
      exact Submodule.subset_span h1OX
    have hvd := valuationDominates_of_dominates'' hν hdR₀
    have hν0 := (hGe.2 ξ hPD hξW.2 ν hν R₀ hR₀ hvd).1 hlc0
    refine ⟨(mem_iff_val_nonneg hν G).2 (by rw [hν0]), (mem_iff_val_nonneg hν _).2 ?_⟩
    rw [AddValuation.map_inv, hν0, neg_zero]
  obtain ⟨Ar, hAr, hRAr, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hRW
  have hpt : IsPoint R := ⟨Ar, hAr, hRAr⟩
  exact ⟨((ChartProperties.krullProperty k).mem hpt).2 (fun ξ hξ hd => (key ξ hξ hd).1),
    ((ChartProperties.krullProperty k).mem hpt).2 (fun ξ hξ hd => (key ξ hξ hd).2)⟩

end
end Foliation.Curves.GlobalStep
